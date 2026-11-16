(* devcompare API corpus: ordinary simplifier/decision-procedure calls.
   Every case prints its full outcome -- theorem (structural form and
   pretty form), residual subgoals, or the exception message -- so the
   two sides' outputs can be diffed line by line.  Run after dump.sml,
   whose structural printers it reuses. *)
open HolKernel Parse boolLib bossLib;
val _ = List.app load ["intLib", "realLib", "pred_setLib", "pairLib",
                       "intSimps", "realSimps", "listSimps", "numSimps"];
(* Unannotated numerals and arithmetic stay at :num; int/real cases
   annotate their types. *)
val _ = (intLib.deprecate_int (); realLib.deprecate_real ();
         numLib.prefer_num ());

fun one_line s = String.translate (fn #"\n" => "\\n" | c => str c) s
fun emit lbl s = print ("CASE " ^ lbl ^ " => " ^ one_line s ^ "\n")
fun thm_out th = DevCmpDump.thm_string th ^ " || " ^ thm_to_string th
fun exn_out e = "EXN " ^ Feedback.exn_to_string e
fun goal_out (asl,w) =
  "[" ^ String.concatWith " ; " (map DevCmpDump.term_string asl) ^
  "] ?- " ^ DevCmpDump.term_string w ^ " || " ^
  String.concatWith ", " (map term_to_string asl) ^ " ?- " ^
  term_to_string w

fun conv lbl (c : conv) t = emit lbl (thm_out (c t) handle e => exn_out e)
fun rule lbl (r : thm -> thm) th =
  emit lbl (thm_out (r th) handle e => exn_out e)
fun tac lbl (t : tactic) g =
  emit lbl
    (let val (gs,vf) = VALID t g (Context.snapshot ())
     in "GOALS " ^ Int.toString (length gs) ^ " " ^
        String.concatWith " && " (map goal_out gs) ^
        (if null gs then " PROVED " ^ thm_out (vf []) else "")
     end handle e => exn_out e)
fun strs lbl f = emit lbl (String.concatWith "," (f ()) handle e => exn_out e)
fun opt NONE = "-" | opt (SOME s) = s

(* ---------------------------------------------------------------------
   Conversions over a term corpus, per simpset
   --------------------------------------------------------------------- *)
val terms = [
  ("and_t", ``p /\ T /\ (q \/ F)``),
  ("beta", ``(\x. x + 1) 3``),
  ("cond_same", ``if p then q else (q:bool)``),
  ("unwind_all", ``!x. x = 3 ==> P (x:num)``),
  ("unwind_ex", ``?x. x = a /\ P (x:num)``),
  ("let", ``(let x = 3 in x + y) = (z:num)``),
  ("negneg", ``~~p ==> (p = T)``),
  ("eqsym", ``((a:num) = b) = (b = a)``),
  ("unchanged", ``P (x:num) : bool``),
  ("pairs", ``FST (x, y) + SND (a, b:num) = (c:num)``),
  ("uncurry", ``(\(x,y). x + y) (1,2:num)``),
  ("suc_eq", ``SUC n = SUC m``),
  ("opt_case", ``(case SOME x of NONE => 0 | SOME y => y + 1) = (z:num)``),
  ("combin", ``I (K a b) = (c:num)``),
  ("arith_lt", ``x + 2 < 5 /\ 0 < x``),
  ("arith_lin", ``2 * x + 3 * x = 5 * x``),
  ("arith_sub", ``x - y + y = (x:num)``),
  ("numeral", ``SUC (SUC 0) + n``),
  ("divmod", ``10 DIV 3 + 10 MOD 3``),
  ("lt_le", ``(x:num) < y ==> x <= y``),
  ("minmax", ``MIN x y <= MAX x (y:num)``),
  ("length", ``LENGTH [a;b;c] + LENGTH (l ++ [x:num])``),
  ("map_nil", ``MAP f (x::xs) = ([]:num list)``),
  ("el", ``EL 1 [a;b;c:num]``),
  ("reverse", ``REVERSE [1;2;3]``),
  ("mem", ``MEM (x:num) [a;b]``),
  ("filter", ``FILTER P [] ++ (l:num list)``),
  ("in_set", ``(x:num) IN {a;b}``),
  ("card", ``CARD {1;2;3}``),
  ("pair_eq", ``((x:num),(y:num)) = (a,b)``),
  ("some_none", ``SOME (x:num) = NONE``),
  ("nil_cons", ``[] = (h:num)::t``),
  ("list_case", ``(case 3::t of [] => 0 | h::t => h) = (z:num)``),
  ("union", ``(x:num) IN {1;2} UNION s``),
  ("int_arith", ``(3:int) * -2 + 1``),
  ("int_lt", ``(x:int) + 1 > x``),
  ("real_arith", ``(2:real) * 3 + 1``),
  ("real_lt", ``(x:real) < y ==> x + 1 < y + 1``),
  ("conj_ctx", ``(x = 3) /\ P (x:num)``),
  ("dnf", ``(a \/ b) /\ c``),
  ("cond_elim", ``P (if b then x else (y:num)) : bool``),
  ("let_c", ``LET (\x. x + 1) (2:num)``),
  ("eta", ``(\x. f x) = (g:num->num)``),
  ("o_i", ``(f o g) x = I (y:num)``),
  ("reduce", ``3 + 4 * 2``),
  ("mod_add", ``(x + 10) MOD 5``),
  ("list_eq", ``[a;b] = [c;d:num]``),
  ("ac_num", ``c + (b + a) = (a:num)``),
  ("ac_conj", ``c /\ (b /\ a) /\ c``),
  ("exists_or", ``?x. P x \/ Q (x:num)``),
  ("forall_and", ``!x. P x /\ Q (x:num)``),
  ("imp_ctx", ``(x = 0) ==> (x + y = (y:num))``)]

val ssets = [
  ("pure", pureSimps.pure_ss), ("bool", bool_ss), ("std", std_ss),
  ("arith", arith_ss), ("list", list_ss), ("srw", srw_ss()),
  ("bool+CONJ", bool_ss ++ boolSimps.CONJ_ss),
  ("bool+DNF", bool_ss ++ boolSimps.DNF_ss),
  ("bool+COND_elim", bool_ss ++ boolSimps.COND_elim_ss),
  ("bool+LET", bool_ss ++ boolSimps.LET_ss),
  ("bool+ETA", bool_ss ++ boolSimps.ETA_ss),
  ("bool+COMBIN", bool_ss ++ combinSimps.COMBIN_ss),
  ("bool+REDUCE", bool_ss ++ numSimps.REDUCE_ss),
  ("arith+MOD", arith_ss ++ numSimps.MOD_ss),
  ("bool+LIST", bool_ss ++ listSimps.LIST_ss),
  ("srw+INT_REDUCE", srw_ss() ++ intSimps.INT_REDUCE_ss),
  ("srw+INT_ARITH", srw_ss() ++ intSimps.INT_ARITH_ss),
  ("srw+REAL_ARITH", srw_ss() ++ realSimps.REAL_ARITH_ss),
  ("bool+AC", bool_ss ++ simpLib.ac_ss [(arithmeticTheory.ADD_ASSOC,
                                 arithmeticTheory.ADD_COMM)]),
  ("std-limit1", simpLib.limit 1 std_ss),
  ("srw-excl-ARITH", srw_ss() -* ["ARITH_RWTS", "ARITH_DP"])]

val _ = List.app
  (fn (sn,ss) =>
      List.app (fn (tn,t) => conv ("SIMP_CONV/" ^ sn ^ "/" ^ tn)
                                  (SIMP_CONV ss []) t) terms)
  ssets

(* Theorem-argument forms *)
val _ = List.app (fn (lbl,args,t) =>
                     conv ("args/" ^ lbl) (SIMP_CONV std_ss args) t)
  [("rewr", [boolTheory.AND_CLAUSES], ``p /\ T``),
   ("excl", [Excl "LENGTH"], ``LENGTH [a;b:num]``),
   ("excl_srw", [], ``LENGTH [a;b:num]``),
   ("cong", [Cong boolTheory.AND_CONG], ``p /\ (p ==> q)``),
   ("sf", [SF boolSimps.CONJ_ss], ``(x = 3) /\ P (x:num)``),
   ("reqd", [ReqD arithmeticTheory.ADD_CLAUSES], ``0 + x = (x:num)``),
   ("conj_thm", [CONJ (ASSUME ``a:bool``) (ASSUME ``b:bool``)],
    ``a /\ b /\ c``),
   ("assume_eq", [ASSUME ``(x:num) = 3``], ``x + 1``),
   ("cond_rewr", [arithmeticTheory.SUB_ADD], ``x - y + y = (x:num)``),
   ("perm", [arithmeticTheory.ADD_COMM], ``a + b + c = (d:num)``)]
val _ = conv "srw/excl" (SIMP_CONV (srw_ss()) [Excl "LENGTH"])
             ``LENGTH [a;b:num]``
val _ = conv "srw/remove_simps"
             (SIMP_CONV (simpLib.remove_simps ["LENGTH"] (srw_ss())) [])
             ``LENGTH [a;b:num]``
val _ = conv "ASM_SIMP_CONV" (simpLib.ASM_SIMP_RULE arith_ss [] o ASSUME)
             ``(x = 3) ==> x + 1 = (4:num)``
val _ = conv "SIMP_PROVE" (simpLib.SIMP_PROVE arith_ss [])
             ``x + 1 = SUC (x:num)``
val _ = conv "SIMP_PROVE/fail" (simpLib.SIMP_PROVE arith_ss []) ``x = (y:num)``

(* Rules *)
val _ = rule "SIMP_RULE" (SIMP_RULE std_ss []) (ASSUME ``FST (a,b) = (c:num)``)
val _ = rule "ASM_SIMP_RULE" (simpLib.ASM_SIMP_RULE arith_ss [])
             (DISCH ``x = 2`` (ASSUME ``x + 1 = (3:num)``))
val _ = rule "SIMP_RULE/unchanged" (SIMP_RULE bool_ss []) (ASSUME ``p:bool``)

(* ---------------------------------------------------------------------
   Tactics over a goal corpus
   --------------------------------------------------------------------- *)
val goals : (string * goal) list = [
  ("subst", ([``x = 3``, ``P (x:num) : bool``], ``P 3 /\ x + 1 = 4``)),
  ("nil", ([``l = [] : num list``], ``LENGTH l + 1 = 1``)),
  ("small", ([], ``!x. x < 2 ==> (x = 0 \/ x = 1)``)),
  ("mp", ([``a ==> b``, ``a:bool``], ``b /\ c``)),
  ("chain", ([``f x = (y:num)``, ``y = 2``], ``f x + 1 = 3``)),
  ("case", ([], ``(case (l:num list) of [] => 0 | h::t => h) = 0``)),
  ("ifsplit", ([], ``if x < 5 then x < 10 else 5 <= (x:num)``)),
  ("asm_rev", ([``x = y + 1``, ``y = (2:num)``], ``x = 3``)),
  ("contra", ([``SOME (x:num) = NONE``], ``F``)),
  ("set", ([], ``(x:num) IN {1;2} ==> x < 3``))]

val gcfg = {strip=true,elimvars=false,droptrues=false,oldestfirst=true}
val tactics : (string * tactic) list = [
  ("SIMP_TAC/std", SIMP_TAC std_ss []),
  ("ASM_SIMP_TAC/arith", ASM_SIMP_TAC arith_ss []),
  ("FULL_SIMP_TAC/arith", FULL_SIMP_TAC arith_ss []),
  ("REV_FULL_SIMP_TAC/arith", simpLib.REV_FULL_SIMP_TAC arith_ss []),
  ("NO_STRIP_FULL_SIMP_TAC", simpLib.NO_STRIP_FULL_SIMP_TAC arith_ss []),
  ("NO_STRIP_REV_FULL_SIMP_TAC", simpLib.NO_STRIP_REV_FULL_SIMP_TAC arith_ss []),
  ("global_simp_tac", simpLib.global_simp_tac gcfg arith_ss []),
  ("simp", simp []), ("fs", fs []), ("rfs", rfs []), ("gs", gs []),
  ("rw", rw []), ("srw_tac", srw_tac [] []),
  ("RW_TAC/arith", RW_TAC arith_ss []),
  ("simp/excl", simp [Excl "LENGTH"]),
  ("fs/SF_CONJ", fs [SF boolSimps.CONJ_ss]),
  ("DECIDE_TAC", DECIDE_TAC),
  ("REWRITE_TAC", REWRITE_TAC []),
  ("ASM_REWRITE_TAC", ASM_REWRITE_TAC [])]

val _ = List.app
  (fn (tn,t) => List.app (fn (gn,g) => tac (tn ^ "/" ^ gn) t g) goals)
  tactics

(* ---------------------------------------------------------------------
   Decision procedures and evaluation
   --------------------------------------------------------------------- *)
val _ = conv "EVAL/fact" EVAL ``FACT 5``
val _ = conv "EVAL/genlist" EVAL ``REVERSE (GENLIST I 5)``
val _ = conv "EVAL/set" EVAL ``CARD {1;2;3;2}``
val _ = conv "DECIDE" (EQT_INTRO o DECIDE)
             ``x < y /\ y < z ==> x + 1 < (z:num)``
val _ = conv "numLib.ARITH_CONV" numLib.ARITH_CONV
             ``x < y ==> 2 * x < 2 * (y:num)``
val _ = conv "intLib.ARITH_CONV" intLib.ARITH_CONV ``(x:int) + 1 > x``
val _ = conv "intLib.COOPER_CONV" intLib.COOPER_CONV
             ``?x:int. 2 * x = 4``
val _ = conv "realLib.REAL_ARITH" (EQT_INTRO o realLib.REAL_ARITH)
             ``(x:real) < y ==> x + 1 < y + 1``
val _ = conv "REWRITE_CONV" (REWRITE_CONV []) ``T /\ p``
val _ = conv "ONCE_REWRITE_CONV"
             (ONCE_REWRITE_CONV [arithmeticTheory.ADD_COMM]) ``a + b = (c:num)``
val _ = conv "METIS" (EQT_INTRO o metisLib.METIS_PROVE [])
             ``(!x. P x ==> Q x) /\ P a ==> Q (a:num)``

(* ---------------------------------------------------------------------
   Simpset/fragment inventories
   --------------------------------------------------------------------- *)
val _ = strs "frags/srw" (fn () => map (opt o simpLib.frag_name) (simpLib.ssfrags_of (srw_ss())))
val _ = strs "frags/arith" (fn () => map (opt o simpLib.frag_name) (simpLib.ssfrags_of arith_ss))
val _ = strs "frags/list" (fn () => map (opt o simpLib.frag_name) (simpLib.ssfrags_of list_ss))
val _ = strs "frag_rewrites/named"
  (fn () => map thm_out (simpLib.frag_rewrites
                           (simpLib.named_rewrites "N" [boolTheory.AND_CLAUSES])))
val _ = strs "frags/merge"
  (fn () => map (opt o simpLib.frag_name)
                (simpLib.ssfrags_of (bool_ss ++ simpLib.merge_ss [simpLib.name_ss "X" (simpLib.rewrites []),
                                                 boolSimps.CONJ_ss])))
val _ = strs "frags/exclude"
  (fn () => map (opt o simpLib.frag_name)
                (simpLib.ssfrags_of (simpLib.exclude_ssfrags ["CONJ"]
                                             (bool_ss ++ boolSimps.CONJ_ss))))

(* ---------------------------------------------------------------------
   Traces (user-visible output)
   --------------------------------------------------------------------- *)
val _ = print "TRACE simplifier.trace=2 begin\n"
val _ = HOLFlags.trace ("simplifier.trace", 2)
          (conv "traced/arith" (SIMP_CONV arith_ss []))
          ``x + 0 < SUC (x:num)``
val _ = print "TRACE end\n"
val _ = print "DONE\n"
