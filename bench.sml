(* devcompare simplifier benchmark: CPU time of simplifier calls on fixed
   inputs, run in a fully built HOL after dump.sml and corpus-inputs.sml.

   Each case is one call (a conversion, rule or tactic, with its simpset and
   theorem list) on one input.  Every input is built before any timing:
   statements come from theories already in the heap and quotations are
   parsed at load.  A case is run once untimed, which warms it up and gives
   its outcome; then batches of n calls are timed with n doubled until a
   batch takes at least the target CPU time.  The timed part of a call is

     - building the conversion or tactic from its simpset and theorem list,
       as a proof script does at each use (`simp [th]` adds th to the
       simpset);
     - applying it to the input;
     - for tactics, applying the validation to the residual goals (each
       closed with mk_thm) to get the theorem, as a finished proof does.

   Exceptions (no change, failure to prove) are outcomes like any other and
   their time counts.  Output lines, flushed one by one:

     BEGIN <id>             before a case starts (a hang leaves it last)
     IN <id> <input>        the input, structurally
     OUT <id> <outcome>     the outcome of the untimed call
     TIME <id> <n> <cpu>    CPU seconds (user + system, GC included) for the
                            last batch of n calls
     PATH <id>              instead of TIME: a timed call raised an
                            exception when the untimed one did not, or the
                            reverse
     AFTER <id> <outcome>   the outcome of one more untimed call after the
                            timed ones, which must equal OUT's
     DONE <cases>           after the last case

   Environment: DEVCMP_BENCH_ONLY names a file of case IDs (one per line) to
   run alone; DEVCMP_BENCH_SEED shuffles the order (suite order without
   it); DEVCMP_BENCH_COUNTS names a file of
   "<id> <n>" lines, and each case then times exactly its n calls (so that
   every process times the same batches); without it, n doubles until a
   batch takes DEVCMP_BENCH_TARGET_MS (default 25). *)

val _ = List.app load ["rich_listTheory", "finite_mapTheory",
                       "sortingTheory", "pred_setSimps"];

fun one_line s = String.translate (fn #"\n" => "\\n" | c => str c) s
fun out s = (TextIO.output (TextIO.stdOut, s ^ "\n");
             TextIO.flushOut TextIO.stdOut)
val thm_out = DevCmpDump.thm_string
val term_out = DevCmpDump.term_string
fun goal_out (asl, w) =
  "[" ^ String.concatWith " ; " (map term_out asl) ^ "] ?- " ^ term_out w
fun exn_out e = "EXN " ^ Feedback.exn_to_string e

(* ---------------------------------------------------------------------
   Cases
   --------------------------------------------------------------------- *)
datatype bench_case =
  Case of {id : string, input : string, run : unit -> string,
           call : unit -> bool}
val cases = ref ([] : bench_case list)
fun add id input (f : unit -> 'a) (show : 'a -> string) =
  cases := Case {id = id, input = input,
                 run = fn () => show (f ()) handle e => exn_out e,
                 call = fn () => (ignore (f ()); false) handle _ => true}
    :: !cases

val ctxt = Context.snapshot ()
fun conv id (mk : unit -> conv) t = add id (term_out t) (fn () => mk () t) thm_out
(* The input of a rule or tactic case includes the theorems its call is
   given (uses), so a changed rewrite theorem shows as a changed input. *)
fun with_uses s [] = s
  | with_uses s uses =
    s ^ " USING " ^ String.concatWith " ; " (map thm_out uses)
fun rule id (mk : unit -> thm -> thm) uses th =
  add id (with_uses (thm_out th) uses) (fn () => mk () th) thm_out
fun tac id (mk : unit -> tactic) uses g =
  add id (with_uses (goal_out g) uses)
      (fn () => let val (gs, vf) = mk () g ctxt
                in (gs, vf (map mk_thm gs)) end)
      (fn (gs, th) => "GOALS " ^ Int.toString (length gs) ^ " " ^
                      String.concatWith " && " (map goal_out gs) ^
                      " THM " ^ thm_out th)

(* ---------------------------------------------------------------------
   Inputs from real theorems.  Per theory: its usual simpset, a short
   rewrite list of its own definitions and lemmas, and statements spread
   evenly over its theorems (by name).
   --------------------------------------------------------------------- *)
fun thm thy name = DB.fetch thy name

val theories : (string * string * simpset * thm list * string list) list = [
  ("bool", "bool_ss", bool_ss,
   [thm "bool" "COND_RAND", thm "bool" "COND_RATOR",
    thm "bool" "FORALL_AND_THM"],
   ["ABS_REP_THM", "COND_EXPAND_OR", "EQ_TRANS", "IMP_CONG", "MONO_AND", "REFL_CLAUSE", "SWAP_FORALL_THM", "literal_case_id"]),
  ("list", "list_ss", list_ss,
   [thm "list" "LENGTH_APPEND", thm "list" "MAP_APPEND",
    thm "list" "EL_MAP", thm "list" "MEM_APPEND", thm "list" "FILTER_APPEND_DISTRIB"],
   ["ALL_DISTINCT_APPEND", "EVERY2_refl", "GENLIST_NUMERALS", "LIST_REL_EL_EQN", "MAP_CONG", "SET_TO_LIST_IND", "adjacent_append2", "splitAtPki_change_predicate"]),
  ("rich_list", "list_ss", list_ss,
   [thm "rich_list" "IS_PREFIX_APPEND", thm "rich_list" "TAKE_APPEND",
    thm "list" "DROP_APPEND", thm "list" "LENGTH_TAKE_EQ"],
   ["ALL_DISTINCT_APPEND_3", "DROP_DROP_T", "FILTER_FLAT", "IS_PREFIX_BUTLAST'", "LIST_REL_REVERSE_EQ", "REPLICATE_EQ_CONS", "TL_SNOC", "two_common_prefixes"]),
  ("arithmetic", "arith_ss", arith_ss,
   [thm "arithmetic" "LEFT_ADD_DISTRIB", thm "arithmetic" "RIGHT_SUB_DISTRIB",
    thm "arithmetic" "MULT_ASSOC", thm "arithmetic" "EXP_ADD"],
   ["ABS_DIFF_ADD_SAME", "DIV_SUB", "INV_PRE_LESS_EQ", "LE_MULT_CANCEL_RBARE", "MOD_ADD_INV", "NOT_ODD_EQ_EVEN", "SUB_LESS_EQ", "transitive_monotone"]),
  ("pair", "std_ss", std_ss,
   [thm "pair" "FORALL_PROD", thm "pair" "EXISTS_PROD", thm "pair" "PAIR_MAP"],
   ["ABS_PAIR_THM", "ELIM_UNCURRY", "LET2_RAND", "PAIR_QUOTIENT", "SND_PAIR_MAP", "UNCURRY_ONE_ONE_THM", "pair_CASE_SWAP", "transitive_LEX"]),
  ("pred_set", "std_ss+PRED_SET_ss", std_ss ++ pred_setSimps.PRED_SET_ss,
   [thm "pred_set" "EXTENSION", thm "pred_set" "SUBSET_DEF",
    thm "pred_set" "IN_UNION", thm "pred_set" "IN_INTER"],
   ["ABSORPTION", "COUNT_11", "FINITE_HAS_SIZE", "INJ_CONG", "MAX_SET_UNION", "SET_MINIMUM", "TC_SUBSET_THM", "union_countable_IFF"]),
  ("option", "std_ss", std_ss,
   [thm "option" "option_case_compute", thm "option" "OPTION_MAP_DEF",
    thm "option" "IS_SOME_DEF"],
   ["EXISTS_OPTION", "IS_SOME_MAP", "OPTION_BIND_eq_case", "OPTION_MAP2_SOME", "OPTION_MCOMP_ID", "SOME_SOME_APPLY", "option_case_compute", "some_intro"]),
  ("integer", "int_ss", intSimps.int_ss,
   [thm "integer" "INT_LDISTRIB", thm "integer" "INT_ADD_ASSOC",
    thm "integer" "INT_LE_REFL"],
   ["EQ_ADDL", "INT_DIVIDES_MUL_BOTH", "INT_GT_REDUCE", "INT_LT_ADDNEG", "INT_MUL", "INT_QUOT", "NUM_INT_EDIV", "tint_of_num_eq"]),
  ("real", "real_ss", realSimps.real_ss,
   [thm "real" "REAL_LDISTRIB", thm "real" "REAL_ADD_ASSOC",
    thm "real" "REAL_LE_REFL"],
   ["ABS_0", "POW_NZ", "REAL_EQ_RMUL_IMP", "REAL_LE_MUL", "REAL_MAX_LE", "REAL_POW_MONO", "SUM_ABS", "sum_ind"])]

(* !x. A1 /\ A2 ==> !y. B ==> C  becomes  ([A1, A2, B], C), inner
   binders renamed apart from the variables already freed. *)
fun strip_goal t =
  let
    fun go avoid t =
      let
        val (vs, body) = strip_forall t
        val vs' = rev (foldl (fn (v, acc) => variant (acc @ avoid) v :: acc)
                             [] vs)
        val body = subst (ListPair.map (op |->) (vs, vs')) body
      in
        if is_imp_only body then
          let val (a, c) = dest_imp body
              val (asl, w) = go (vs' @ avoid) c
          in (strip_conj a @ asl, w) end
        else ([], body)
      end
  in go (free_vars t) t end

(* The step goals of Induct (those with an inductive hypothesis). *)
fun step_goals t =
  List.filter (not o null o fst) (#1 (Induct ([], t) ctxt))
  handle HOL_ERR _ => []

fun theory_cases (thy, ssname, ss, thl, names) =
  let
    val stmts = map (fn n => (thy ^ "." ^ n, thm thy n)) names
    fun each f = List.app f stmts
  in
    each (fn (n, th) =>
      let val t = concl th
          val g = ([], t)
          val sg = strip_goal t
      in
        conv ("conv/bool_ss/" ^ n) (fn () => SIMP_CONV bool_ss []) t;
        conv ("conv/std_ss/" ^ n) (fn () => SIMP_CONV std_ss []) t;
        if mem ssname ["bool_ss", "std_ss"] then ()
        else conv ("conv/" ^ ssname ^ "/" ^ n) (fn () => SIMP_CONV ss []) t;
        conv ("conv/srw_ss/" ^ n) (fn () => SIMP_CONV (srw_ss()) []) t;
        rule ("rule/SIMP_RULE/" ^ n) (fn () => SIMP_RULE ss thl) thl
             (SPEC_ALL th);
        tac ("goal/simp/" ^ n) (fn () => simp []) [] g;
        tac ("goal/rw/" ^ n) (fn () => rw []) [] g;
        tac ("goal/SIMP_TAC/" ^ n) (fn () => SIMP_TAC ss []) [] g;
        tac ("thms/simp/" ^ n) (fn () => simp thl) thl g;
        tac ("thms/fs/" ^ n) (fn () => fs thl) thl sg;
        tac ("thms/gvs/" ^ n) (fn () => gvs thl) thl sg;
        if null (fst sg) then ()
        else (tac ("asm/ASM_SIMP_TAC/" ^ n) (fn () => ASM_SIMP_TAC ss []) [] sg;
              tac ("asm/FULL_SIMP_TAC/" ^ n) (fn () => FULL_SIMP_TAC ss []) [] sg;
              tac ("asm/fs/" ^ n) (fn () => fs []) [] sg;
              tac ("asm/rfs/" ^ n) (fn () => rfs []) [] sg;
              tac ("asm/gs/" ^ n) (fn () => gs []) [] sg;
              tac ("asm/gvs/" ^ n) (fn () => gvs []) [] sg);
        case step_goals t of
            [] => ()
          | sgl => List.app (fn (i, sg) =>
                    let val n = n ^ "#" ^ Int.toString i
                    in tac ("ind/simp/" ^ n) (fn () => simp []) [] sg;
                       tac ("ind/fs/" ^ n) (fn () => fs thl) thl sg;
                       tac ("ind/gvs/" ^ n) (fn () => gvs []) [] sg
                    end) (Lib.enumerate 1 sgl)
      end);
    (* Heavy goals: one statement's stripped goal with every other
       statement of the theory, and their stripped hypotheses, as
       assumptions, as in long proofs where gvs and fs spend their time
       in assumption rounds. *)
    List.app (fn (n, th) =>
      let val (asl, w) = strip_goal (concl th)
          val others = List.filter (fn (m, _) => m <> n) stmts
          val extra = List.concat (map (fn (_, t) =>
                        concl t :: fst (strip_goal (concl t))) others)
          val g = (asl @ extra, w)
      in
        tac ("heavy/fs/" ^ n) (fn () => fs []) [] g;
        tac ("heavy/gs/" ^ n) (fn () => gs []) [] g;
        tac ("heavy/gvs/" ^ n) (fn () => gvs []) [] g;
        tac ("heavy/ASM_SIMP_TAC/" ^ n) (fn () => ASM_SIMP_TAC (srw_ss()) []) [] g
      end) (List.take (stmts, Int.min (2, length stmts)))
  end

val _ = List.app theory_cases theories

(* ---------------------------------------------------------------------
   Real proofs from HOL's own theory scripts: tactics made only of
   simplifier calls (with their original simpsets and rewrite lists) and
   Induct/Cases/strip steps, replayed whole on the stored statement, with
   the script's ancestor theories opened.  The simpset is today's fully
   loaded one, not the one at the script's proof, so a replay can differ
   from the original run.  `uses` lists the theorems the tactic names, so
   that a changed lemma shows as a changed input.
   --------------------------------------------------------------------- *)
fun proof thy name uses (mk : unit -> tactic) =
  tac ("proof/" ^ thy ^ "." ^ name) mk uses ([], concl (thm thy name))

local open arithmeticTheory pairTheory pred_setTheory relationTheory
           combinTheory listTheory in
val _ = proof "list" "INDEX_OF_eq_NONE"
  [INDEX_OF_def, INDEX_FIND_def, INDEX_FIND_add]
  (fn () =>
  gen_tac \\ Induct
  \\ rw[INDEX_OF_def, INDEX_FIND_def]
  \\ rw[Once INDEX_FIND_add]
  \\ fs[INDEX_OF_def])
end

local open combinTheory arithmeticTheory prim_recTheory pred_setTheory
           listTheory pairTheory rich_listTheory in
val _ = proof "rich_list" "LASTN"
  [LASTN_def, REVERSE_SNOC, TAKE, REVERSE_DEF, SNOC_APPEND]
  (fn () =>
  FULL_SIMP_TAC std_ss [LASTN_def,REVERSE_SNOC,
    TAKE,REVERSE_DEF]
  THEN FULL_SIMP_TAC std_ss [SNOC_APPEND])
val _ = proof "rich_list" "IS_PREFIX_EQ_REWRITE"
  [IS_PREFIX_EQ_TAKE, LENGTH_TAKE, TAKE_EQ_REWRITE]
  (fn () =>
    rw [IS_PREFIX_EQ_TAKE]
 >> rw [LENGTH_TAKE, TAKE_EQ_REWRITE])
val _ = proof "rich_list" "chunks_tr_thm"
  [FUN_EQ_THM, chunks_tr_def, chunks_tr_aux_thm]
  (fn () =>
  simp[FUN_EQ_THM, chunks_tr_def]
  \\ Cases \\ rw[chunks_tr_aux_thm])
val _ = proof "rich_list" "TAKE_PRE_LENGTH"
  [LENGTH_NIL, TAKE_def, FRONT_DEF, PRE_SUB1]
  (fn () =>
   Induct
   THEN SRW_TAC[][LENGTH_NIL,TAKE_def]
   THEN FULL_SIMP_TAC(srw_ss())[FRONT_DEF,PRE_SUB1])
val _ = proof "rich_list" "sublist_member_sing"
  [sublist_nil, sublist_cons, sublist_cons_include]
  (fn () =>
  Induct >-
  rw[] >>
  rw[] >-
  rw[sublist_nil, GSYM sublist_cons] >>
  rw[sublist_cons_include])
end

local open pred_setTheory sumTheory pairTheory relationTheory
           finite_mapTheory in
val _ = proof "finite_map" "FMERGE_FEMPTY"
  [fmap_EQ_THM, FMERGE_DEF, FDOM_FEMPTY, NOT_IN_EMPTY, UNION_EMPTY]
  (fn () =>
  SIMP_TAC std_ss [GSYM fmap_EQ_THM] THEN
  SIMP_TAC std_ss [FMERGE_DEF, FDOM_FEMPTY, NOT_IN_EMPTY,
        UNION_EMPTY])
val _ = proof "finite_map" "FUNION_FMERGE_WITH_KEY"
  [fmap_eq_flookup, FLOOKUP_FMERGE_WITH_KEY, FLOOKUP_FUNION,
   FLOOKUP_DEF, DISJOINT_ALT]
  (fn () =>
  rw[fmap_eq_flookup, FLOOKUP_FMERGE_WITH_KEY, FLOOKUP_FUNION] >>
  CASE_TAC >> simp[] >> CASE_TAC >> simp[] >> gvs[FLOOKUP_DEF, DISJOINT_ALT])
val _ = proof "finite_map" "DOMSUB_COMMUTES"
  [fmap_EQ, DELETE_COMM, FUN_EQ_THM, DOMSUB_FAPPLY_THM]
  (fn () =>
  SRW_TAC [][GSYM fmap_EQ,DELETE_COMM] THEN
  SRW_TAC [][FUN_EQ_THM,DOMSUB_FAPPLY_THM] THEN
  SRW_TAC [][])
val _ = proof "finite_map" "FUPDATE_LIST_EQ_FEMPTY"
  [EQ_IMP_THM, FUPDATE_LIST_THM, fmap_EQ_THM, FDOM_FUPDATE_LIST]
  (fn () =>
  srw_tac[][EQ_IMP_THM,FUPDATE_LIST_THM] >>
  full_simp_tac(srw_ss())[GSYM fmap_EQ_THM,FDOM_FUPDATE_LIST])
val _ = proof "finite_map" "o_f_FUNION"
  [fmap_EQ_THM, FUNION_DEF, o_f_FAPPLY]
  (fn () =>
  simp[GSYM fmap_EQ_THM,FUNION_DEF] >>
  rw[o_f_FAPPLY])
val _ = proof "finite_map" "FUPDATE_EQ_FUNION"
  [fmap_EQ_THM, FDOM_FUPDATE, FAPPLY_FUPDATE_THM, FUNION_DEF,
   EXTENSION]
  (fn () =>
  gen_tac >> Cases >>
  simp[GSYM fmap_EQ_THM,FDOM_FUPDATE,FAPPLY_FUPDATE_THM,FUNION_DEF] >>
  simp[EXTENSION])
val _ = proof "finite_map" "FDIFF_FUNION"
  [FDIFF_def, DRESTRICTED_FUNION, fmap_eq_flookup, FLOOKUP_DRESTRICT,
   FLOOKUP_FUNION, FLOOKUP_DEF]
  (fn () =>
  rw[FDIFF_def, DRESTRICTED_FUNION] >>
  rw[fmap_eq_flookup] >>
  rw[FLOOKUP_DRESTRICT, FLOOKUP_FUNION] >> fs[] >>
  rw[FLOOKUP_DEF])
val _ = proof "finite_map" "FDIFF_FDOMSUB_INSERT"
  [fmap_eq_flookup, FDIFF_def, FLOOKUP_DRESTRICT, DOMSUB_FLOOKUP_THM]
  (fn () =>
  rw[fmap_eq_flookup,FDIFF_def,FLOOKUP_DRESTRICT,DOMSUB_FLOOKUP_THM] >>
  rw[] >> gvs[])
val _ = proof "finite_map" "FDIFF_BOUND"
  [FDIFF_def, fmap_eq_flookup, FLOOKUP_DRESTRICT, flookup_thm]
  (fn () =>
  rw[FDIFF_def,fmap_eq_flookup,FLOOKUP_DRESTRICT] >>
  rw[] >> gvs[flookup_thm])
val _ = proof "finite_map" "TO_FLOOKUP"
  [SUBMAP_FLOOKUP_EQN, FLOOKUP_DEF, FRANGE_DEF, FEVERY_DEF,
   fmap_eq_flookup, FUN_EQ_THM]
  (fn () =>
  fs [SUBMAP_FLOOKUP_EQN,FLOOKUP_DEF,FRANGE_DEF,FEVERY_DEF]
  \\ fs [fmap_eq_flookup] \\ fs [FUN_EQ_THM])
end

local open numpairTheory pairTheory numTheory prim_recTheory
           arithmeticTheory WhileTheory dividesTheory combinTheory
           relationTheory optionTheory pred_setTheory in
val _ = proof "pred_set" "DIFF_INTER2"
  [DIFF_DEF, INTER_DEF, EXTENSION, GSPECIFICATION, LEFT_AND_OVER_OR]
  (fn () =>
  RW_TAC std_ss [DIFF_DEF,INTER_DEF,EXTENSION]
  >> RW_TAC std_ss [GSPECIFICATION,LEFT_AND_OVER_OR])
val _ = proof "pred_set" "IMAGE_11"
  [EQ_IMP_THM, EXTENSION]
  (fn () =>
  STRIP_TAC THEN SIMP_TAC (srw_ss()) [EQ_IMP_THM] THEN
  SRW_TAC [boolSimps.DNF_ss][EXTENSION, EQ_IMP_THM])
val _ = proof "pred_set" "FINITE_COUNT"
  [COUNT_ZERO, FINITE_EMPTY, COUNT_SUC, FINITE_INSERT]
  (fn () =>
   Induct THENL
   [RW_TAC bool_ss [COUNT_ZERO, FINITE_EMPTY],
    RW_TAC bool_ss [COUNT_SUC, FINITE_INSERT]])
val _ = proof "pred_set" "COUNT_MONO"
  [count_def, SUBSET_DEF, GSPECIFICATION]
  (fn () =>
    SRW_TAC [] [count_def, SUBSET_DEF, GSPECIFICATION]
 >> RW_TAC arith_ss [])
val _ = proof "pred_set" "BIGUNION_SING"
  [EXTENSION, IN_BIGUNION, IN_INSERT, NOT_IN_EMPTY]
  (fn () =>
  SIMP_TAC bool_ss [EXTENSION, IN_BIGUNION, IN_INSERT, NOT_IN_EMPTY] THEN
  SIMP_TAC bool_ss [GSYM EXTENSION])
val _ = proof "pred_set" "partitions_inj"
  [partitions_thm, SET_EQ_SUBSET, SUBSET_DEF, EXISTS_UNIQUE_THM]
  (fn () =>
  rw[partitions_thm]
  \\ rw[SET_EQ_SUBSET]
  \\ fs[SUBSET_DEF, EXISTS_UNIQUE_THM] \\ REV_FULL_SIMP_TAC(srw_ss())[])
val _ = proof "pred_set" "SING_partitions"
  [partitions_thm, EQ_IMP_THM, SET_EQ_SUBSET, SUBSET_DEF,
   EXISTS_UNIQUE_THM]
  (fn () =>
  rw[partitions_thm]
  \\ rw[EQ_IMP_THM]
  >- ( rw[SET_EQ_SUBSET] \\ rw[SUBSET_DEF] \\ fs[EXISTS_UNIQUE_THM] )
  >- ( strip_tac \\ fs[] )
  \\ simp[EXISTS_UNIQUE_THM])
val _ = proof "pred_set" "equivalence_same_part"
  [ALT_equivalence, FUN_EQ_THM, EQ_IMP_THM]
  (fn () =>
  rw[ALT_equivalence]
  \\ rw[Once FUN_EQ_THM, SimpRHS]
  \\ rw[EQ_IMP_THM])
end

local open rich_listTheory combinTheory pairTheory relationTheory
           listTheory arithmeticTheory pred_setTheory sortingTheory in
val _ = proof "sorting" "PART3_FILTER"
  [PART3_DEF, PAIR_MAP, FILTER]
  (fn () =>
    Induct THEN RW_TAC std_ss [PART3_DEF, PAIR_MAP, FILTER] THEN
    FULL_SIMP_TAC std_ss [])
end

(* ---------------------------------------------------------------------
   The API corpus's hand-written terms and goals (small calls)
   --------------------------------------------------------------------- *)
val _ = List.app (fn (n, t) =>
          conv ("corpus/SIMP_CONV-srw/" ^ n) (fn () => SIMP_CONV (srw_ss()) []) t)
        terms
val _ = List.app (fn (tn, mk) =>
          List.app (fn (gn, g) => tac ("corpus/" ^ tn ^ "/" ^ gn) mk [] g) goals)
        [("simp", fn () => simp []), ("fs", fn () => fs []),
         ("gs", fn () => gs []), ("gvs", fn () => gvs []),
         ("rw", fn () => rw []),
         ("FULL_SIMP_TAC-arith", fn () => FULL_SIMP_TAC arith_ss [])]

(* ---------------------------------------------------------------------
   Run
   --------------------------------------------------------------------- *)
val all_cases = rev (!cases)
fun case_id (Case {id, ...}) = id

val selected =
  case OS.Process.getEnv "DEVCMP_BENCH_ONLY" of
      NONE => all_cases
    | SOME file =>
      let
        val ids = List.filter (fn s => s <> "")
                    (String.tokens (fn c => c = #"\n")
                       (TextIO.inputAll (TextIO.openIn file)))
        val known = map case_id all_cases
        val _ = case List.find (fn i => not (mem i known)) ids of
                    SOME i => raise Fail ("bench: unknown case ID " ^ i)
                  | NONE => ()
      in
        List.filter (fn c => mem (case_id c) ids) all_cases
      end

(* With DEVCMP_BENCH_SEED, a seeded Fisher-Yates permutation, so that
   what ran before a case differs between processes. *)
val selected =
  case OS.Process.getEnv "DEVCMP_BENCH_SEED" of
      NONE => selected
    | SOME s =>
      let
        val a = Array.fromList selected
        val st =
          ref (case Option.mapPartial
                      (Option.filter (fn n => n >= 0 andalso Int.toString n = s))
                      (Int.fromString s) of
                   SOME n => Word.fromInt n
                 | NONE => raise Fail ("bench: bad DEVCMP_BENCH_SEED " ^ s))
        fun next k = (st := !st * 0w1103515245 + 0w12345;
                      Word.toInt (Word.mod (Word.>> (!st, 0w16),
                                            Word.fromInt k)))
        fun go i =
          if i <= 0 then ()
          else let val j = next (i + 1)
                   val t = Array.sub (a, i)
               in Array.update (a, i, Array.sub (a, j));
                  Array.update (a, j, t); go (i - 1) end
      in go (Array.length a - 1); Array.foldr (op ::) [] a end

val target =
  case OS.Process.getEnv "DEVCMP_BENCH_TARGET_MS" of
      NONE => 0.025
    | SOME s => case Real.fromString s of
                    SOME ms => ms / 1000.0
                  | NONE => raise Fail ("bench: bad DEVCMP_BENCH_TARGET_MS " ^ s)

val timer = Timer.startCPUTimer ()
fun cpu () = let val {usr, sys} = Timer.checkCPUTimer timer
             in Time.toReal usr + Time.toReal sys end
(* repeat n call raised: run call n times; true if each call raised an
   exception exactly when `raised` says (the warm-up's path). *)
fun repeat 0 _ _ = true
  | repeat n call raised =
    let val same = call () = raised
    in repeat (n - 1) call raised andalso same end
fun timed n call raised =
  let val t0 = cpu ()
      val same = repeat n call raised
  in (n, cpu () - t0, same) end
val counts =
  case OS.Process.getEnv "DEVCMP_BENCH_COUNTS" of
      NONE => NONE
    | SOME file =>
      SOME (map (fn l => case String.tokens Char.isSpace l of
                             [id, n] =>
                             (case Int.fromString n of
                                  SOME k => if k > 0 andalso Int.toString k = n
                                            then (id, k)
                                            else raise Fail ("bench: bad count line " ^ l)
                                | NONE => raise Fail ("bench: bad count line " ^ l))
                           | _ => raise Fail ("bench: bad count line " ^ l))
                (List.filter (fn s => s <> "")
                   (String.tokens (fn c => c = #"\n")
                      (TextIO.inputAll (TextIO.openIn file)))))
fun batch id call raised =
  case counts of
      SOME cs =>
      (case List.find (fn (i, _) => i = id) cs of
           SOME (_, n) => timed n call raised
         | NONE => raise Fail ("bench: no call count for " ^ id))
    | NONE =>
      let fun go n = let val r as (_, t, same) = timed n call raised
                     in if t >= target orelse not same then r
                        else go (2 * n) end
      in go 1 end

val _ = PolyML.fullGC ()
val _ = List.app
          (fn Case {id, input, run, call} =>
              (out ("BEGIN " ^ id);
               out ("IN " ^ id ^ " " ^ one_line input);
               let val outcome = run ()
                   val raised = String.isPrefix "EXN " outcome
                   val _ = out ("OUT " ^ id ^ " " ^ one_line outcome)
                   val (n, t, same) = batch id call raised
               in if same then
                    out ("TIME " ^ id ^ " " ^ Int.toString n ^ " " ^
                         Real.fmt (StringCvt.FIX (SOME 6)) t)
                  else out ("PATH " ^ id);
                  out ("AFTER " ^ id ^ " " ^ one_line (run ()))
               end))
          selected
val _ = out ("DONE " ^ Int.toString (length selected))
