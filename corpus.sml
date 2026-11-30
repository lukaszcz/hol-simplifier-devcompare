(* devcompare API corpus: ordinary simplifier/decision-procedure calls.
   Every case prints its full outcome -- theorem (structural form and
   pretty form), residual subgoals, or the exception message -- so the
   two sides' outputs can be diffed line by line.  Run after dump.sml,
   whose structural printers it reuses, and corpus-inputs.sml, which
   defines the terms and goals. *)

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
