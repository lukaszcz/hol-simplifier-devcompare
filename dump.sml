(* devcompare theorem dumper.  Grammar-independent: terms and types are
   printed structurally, so a difference here is a difference in the
   logical content of a theory, not in how it is printed. *)
structure DevCmpDump =
struct
open HolKernel

fun ty_s acc ty =
  if is_vartype ty then dest_vartype ty :: acc
  else
    let val {Thy,Tyop,Args} = dest_thy_type ty
        val acc = (Thy ^ "$" ^ Tyop) :: acc
    in
      if null Args then acc
      else
        ")" :: #2 (List.foldl
                     (fn (a,(first,acc)) =>
                         (false, ty_s ((if first then "(" else ",") :: acc) a))
                     (true,acc) Args)
    end

fun tm_s acc t =
  case dest_term t of
      VAR (n,ty) => ")" :: ty_s (":" :: n :: "V(" :: acc) ty
    | CONST {Name,Thy,Ty} =>
        ")" :: ty_s (":" :: Name :: "$" :: Thy :: "C(" :: acc) Ty
    | COMB (f,x) => ")" :: tm_s (" " :: tm_s ("A(" :: acc) f) x
    | LAMB (v,b) => ")" :: tm_s ("." :: tm_s ("L(" :: acc) v) b

fun term_string t = String.concat (List.rev (tm_s [] t))
fun type_string ty = String.concat (List.rev (ty_s [] ty))

fun sort_strings l = Listsort.sort String.compare l

fun thm_string th =
  let val (oracles,axioms) = Tag.dest_tag (Thm.tag th)
      val hs = sort_strings (map term_string (hyp th))
  in
    "tags[" ^ String.concatWith "," (sort_strings oracles) ^ ";" ^
    String.concatWith "," (sort_strings axioms) ^ "] hyps[" ^
    String.concatWith " ; " hs ^ "] |- " ^ term_string (concl th)
  end

fun dump_theory out thy =
  let
    fun line s = TextIO.output (out, s ^ "\n")
    val DB.THEORY (_, {types,consts,parents,axioms,definitions,theorems}) =
        DB.dest_theory thy
    fun named kind (n,th) = line ("THM " ^ thy ^ " " ^ kind ^ " " ^ n ^ " " ^
                                  thm_string th)
    fun byname l = Listsort.sort (fn ((a,_),(b,_)) => String.compare (a,b)) l
    fun setdelta (ThmSetData.ADD ({Thy,Name},th)) =
          "ADD " ^ Thy ^ "." ^ Name ^ " " ^ thm_string th
      | setdelta (ThmSetData.REMOVE s) = "REMOVE " ^ s
  in
    line ("THY " ^ thy);
    line ("PARENTS " ^ thy ^ " " ^
          String.concatWith " " (sort_strings parents));
    List.app (fn (n,a) => line ("TYPE " ^ thy ^ " " ^ n ^ " " ^
                                Int.toString a)) (byname types);
    List.app (fn (n,ty) => line ("CONST " ^ thy ^ " " ^ n ^ " " ^
                                 type_string ty)) (byname consts);
    List.app (named "axiom") (byname axioms);
    List.app (named "definition") (byname definitions);
    List.app (named "theorem") (byname theorems);
    List.app
      (fn st =>
          List.app (fn d => line ("SET " ^ thy ^ " " ^ st ^ " " ^
                                  setdelta d))
                   (ThmSetData.theory_data {settype = st, thy = thy}))
      (sort_strings (ThmSetData.all_set_types ()))
  end

(* One theory per entry: (directory, theory name).  Failures are reported
   per theory so that one bad load does not hide the rest of a batch. *)
fun run outfile entries =
  let
    val out = TextIO.openOut outfile
    fun one (dir,thy) =
      (if List.exists (fn d => d = dir) (!loadPath) then ()
       else loadPath := dir :: !loadPath;
       load (thy ^ "Theory");
       dump_theory out thy;
       TextIO.flushOut out)
      handle e =>
        (TextIO.output (out, "FAILED " ^ thy ^ " " ^
                             String.translate
                               (fn #"\n" => " " | c => str c)
                               (General.exnMessage e) ^ "\n");
         TextIO.flushOut out)
  in
    List.app one entries;
    TextIO.closeOut out
  end

end
