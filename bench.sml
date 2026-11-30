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
     DONE <cases>           after the last case

   Environment: DEVCMP_BENCH_ONLY names a file of case IDs (one per line) to
   run alone, in suite order; DEVCMP_BENCH_TARGET_MS is the batch target
   (default 25). *)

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
           call : unit -> unit}
val cases = ref ([] : bench_case list)
fun add id input (f : unit -> 'a) (show : 'a -> string) =
  cases := Case {id = id, input = input,
                 run = fn () => show (f ()) handle e => exn_out e,
                 call = fn () => ignore (f ()) handle _ => ()} :: !cases

val ctxt = Context.snapshot ()
fun conv id (mk : unit -> conv) t = add id (term_out t) (fn () => mk () t) thm_out
fun rule id (mk : unit -> thm -> thm) th =
  add id (thm_out th) (fn () => mk () th) thm_out
fun tac id (mk : unit -> tactic) g =
  add id (goal_out g)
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
   [thm "bool" "IMP_DISJ_THM", thm "bool" "DE_MORGAN_THM",
    thm "bool" "LEFT_AND_OVER_OR"],
   STATEMENTS_bool),
  ("list", "list_ss", list_ss,
   [thm "list" "LENGTH_APPEND", thm "list" "MAP_APPEND",
    thm "list" "EL_MAP", thm "list" "MEM_APPEND", thm "list" "FILTER_APPEND_DISTRIB"],
   STATEMENTS_list),
  ("rich_list", "list_ss", list_ss,
   [thm "rich_list" "IS_PREFIX_APPEND", thm "list" "TAKE_APPEND",
    thm "list" "DROP_APPEND", thm "list" "LENGTH_TAKE_EQ"],
   STATEMENTS_rich_list),
  ("arithmetic", "arith_ss", arith_ss,
   [thm "arithmetic" "LEFT_ADD_DISTRIB", thm "arithmetic" "RIGHT_SUB_DISTRIB",
    thm "arithmetic" "MULT_ASSOC", thm "arithmetic" "EXP_ADD"],
   STATEMENTS_arithmetic),
  ("pair", "std_ss", std_ss,
   [thm "pair" "FORALL_PROD", thm "pair" "EXISTS_PROD", thm "pair" "PAIR_MAP"],
   STATEMENTS_pair),
  ("pred_set", "std_ss+PRED_SET_ss", std_ss ++ pred_setSimps.PRED_SET_ss,
   [thm "pred_set" "EXTENSION", thm "pred_set" "SUBSET_DEF",
    thm "pred_set" "IN_UNION", thm "pred_set" "IN_INTER"],
   STATEMENTS_pred_set),
  ("option", "std_ss", std_ss,
   [thm "option" "option_case_compute", thm "option" "OPTION_MAP_DEF",
    thm "option" "IS_SOME_DEF"],
   STATEMENTS_option),
  ("integer", "int_ss", intSimps.int_ss,
   [thm "integer" "INT_LDISTRIB", thm "integer" "INT_ADD_ASSOC",
    thm "integer" "INT_LE_REFL"],
   STATEMENTS_integer),
  ("real", "real_ss", realSimps.real_ss,
   [thm "real" "REAL_LDISTRIB", thm "real" "REAL_ADD_ASSOC",
    thm "real" "REAL_LE_REFL"],
   STATEMENTS_real)]

(* !x. A1 /\ A2 ==> !y. B ==> C  becomes  ([A1, A2, B], C) *)
fun strip_goal t =
  let val body = snd (strip_forall t)
  in
    if is_imp_only body then
      let val (a, c) = dest_imp body
          val (asl, w) = strip_goal c
      in (strip_conj a @ asl, w) end
    else ([], body)
  end

(* The step goals of Induct (those with an inductive hypothesis). *)
fun step_goals t =
  List.filter (not o null o fst) (#1 (Induct ([], t) ctxt))
  handle HOL_ERR _ => []

fun theory_cases (thy, ssname, ss, thl, names) =
  let
    val stmts = map (fn n => (thy ^ "." ^ n, thm thy n)) names
    fun each f = List.app f stmts
    val native = ssname
  in
    each (fn (n, th) =>
      let val t = concl th
          val g = ([], t)
          val sg = strip_goal t
      in
        conv ("conv/bool_ss/" ^ n) (fn () => SIMP_CONV bool_ss []) t;
        conv ("conv/std_ss/" ^ n) (fn () => SIMP_CONV std_ss []) t;
        conv ("conv/" ^ native ^ "/" ^ n) (fn () => SIMP_CONV ss []) t;
        conv ("conv/srw_ss/" ^ n) (fn () => SIMP_CONV (srw_ss()) []) t;
        rule ("rule/SIMP_RULE/" ^ n) (fn () => SIMP_RULE ss thl) (SPEC_ALL th);
        tac ("goal/simp/" ^ n) (fn () => simp []) g;
        tac ("goal/rw/" ^ n) (fn () => rw []) g;
        tac ("goal/SIMP_TAC/" ^ n) (fn () => SIMP_TAC ss []) g;
        tac ("thms/simp/" ^ n) (fn () => simp thl) g;
        tac ("thms/fs/" ^ n) (fn () => fs thl) sg;
        tac ("thms/gvs/" ^ n) (fn () => gvs thl) sg;
        if null (fst sg) then ()
        else (tac ("asm/ASM_SIMP_TAC/" ^ n) (fn () => ASM_SIMP_TAC ss []) sg;
              tac ("asm/FULL_SIMP_TAC/" ^ n) (fn () => FULL_SIMP_TAC ss []) sg;
              tac ("asm/fs/" ^ n) (fn () => fs []) sg;
              tac ("asm/rfs/" ^ n) (fn () => rfs []) sg;
              tac ("asm/gs/" ^ n) (fn () => gs []) sg;
              tac ("asm/gvs/" ^ n) (fn () => gvs []) sg);
        case step_goals t of
            [] => ()
          | sgl => List.app (fn (i, sg) =>
                    let val n = n ^ "#" ^ Int.toString i
                    in tac ("ind/simp/" ^ n) (fn () => simp []) sg;
                       tac ("ind/fs/" ^ n) (fn () => fs thl) sg;
                       tac ("ind/gvs/" ^ n) (fn () => gvs []) sg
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
        tac ("heavy/fs/" ^ n) (fn () => fs []) g;
        tac ("heavy/gs/" ^ n) (fn () => gs []) g;
        tac ("heavy/gvs/" ^ n) (fn () => gvs []) g;
        tac ("heavy/ASM_SIMP_TAC/" ^ n) (fn () => ASM_SIMP_TAC (srw_ss()) []) g
      end) (List.take (stmts, Int.min (2, length stmts)))
  end

val _ = List.app theory_cases theories

(* ---------------------------------------------------------------------
   Real proofs from HOL's own theory scripts: tactics made only of
   simplifier calls (with their original simpsets and rewrite lists) and
   Induct/Cases/strip steps, replayed whole on the stored statement.  The
   simpset is today's fully loaded one, not the one at the script's
   proof, so a replay can differ from the original run.
   --------------------------------------------------------------------- *)
fun proof thy name (mk : unit -> tactic) =
  tac ("proof/" ^ thy ^ "." ^ name) mk ([], concl (thm thy name))

local open listTheory in
val _ = proof "list" "INDEX_OF_eq_NONE" (fn () =>
  gen_tac \\ Induct
  \\ rw[INDEX_OF_def, INDEX_FIND_def]
  \\ rw[Once INDEX_FIND_add]
  \\ fs[INDEX_OF_def])
val _ = proof "list" "GENLIST_PLUS_APPEND" (fn () =>
   rw [Once arithmeticTheory.ADD_SYM, SimpRHS]
   >> RW_TAC arith_ss [GENLIST_APPEND]
   >> SRW_TAC [ETA_ss] [arithmeticTheory.ADD_ASSOC])
end

local open listTheory rich_listTheory in
val _ = proof "rich_list" "LASTN" (fn () =>
  FULL_SIMP_TAC std_ss [LASTN_def,REVERSE_SNOC,
    TAKE,REVERSE_DEF]
  THEN FULL_SIMP_TAC std_ss [SNOC_APPEND])
val _ = proof "rich_list" "IS_PREFIX_EQ_REWRITE" (fn () =>
    rw [IS_PREFIX_EQ_TAKE]
 >> rw [LENGTH_TAKE, TAKE_EQ_REWRITE])
val _ = proof "rich_list" "chunks_tr_thm" (fn () =>
  simp[FUN_EQ_THM, chunks_tr_def]
  \\ Cases \\ rw[chunks_tr_aux_thm])
val _ = proof "rich_list" "TAKE_PRE_LENGTH" (fn () =>
   Induct
   THEN SRW_TAC[][LENGTH_NIL,TAKE_def]
   THEN FULL_SIMP_TAC(srw_ss())[FRONT_DEF,PRE_SUB1])
val _ = proof "rich_list" "COUNT_LIST_compute" (fn () =>
   Induct
   THEN SRW_TAC [] [COUNT_LIST_GENLIST, GENLIST, COUNT_LIST_AUX_def, SNOC_APPEND]
   THEN FULL_SIMP_TAC (srw_ss()) [COUNT_LIST_GENLIST, COUNT_LIST_AUX])
val _ = proof "rich_list" "sublist_member_sing" (fn () =>
  Induct >-
  rw[] >>
  rw[] >-
  rw[sublist_nil, GSYM sublist_cons] >>
  rw[sublist_cons_include])
end

local open pred_setTheory finite_mapTheory in
val _ = proof "finite_map" "FMERGE_FEMPTY" (fn () =>
  SIMP_TAC std_ss [GSYM fmap_EQ_THM] THEN
  SIMP_TAC std_ss [FMERGE_DEF, FDOM_FEMPTY, NOT_IN_EMPTY,
        UNION_EMPTY])
val _ = proof "finite_map" "FUNION_FMERGE_WITH_KEY" (fn () =>
  rw[fmap_eq_flookup, FLOOKUP_FMERGE_WITH_KEY, FLOOKUP_FUNION] >>
  CASE_TAC >> simp[] >> CASE_TAC >> simp[] >> gvs[FLOOKUP_DEF, DISJOINT_ALT])
val _ = proof "finite_map" "DOMSUB_COMMUTES" (fn () =>
  SRW_TAC [][GSYM fmap_EQ,DELETE_COMM] THEN
  SRW_TAC [][FUN_EQ_THM,DOMSUB_FAPPLY_THM] THEN
  SRW_TAC [][])
val _ = proof "finite_map" "FUPDATE_LIST_EQ_FEMPTY" (fn () =>
  srw_tac[][EQ_IMP_THM,FUPDATE_LIST_THM] >>
  full_simp_tac(srw_ss())[GSYM fmap_EQ_THM,FDOM_FUPDATE_LIST])
val _ = proof "finite_map" "o_f_FUNION" (fn () =>
  simp[GSYM fmap_EQ_THM,FUNION_DEF] >>
  rw[o_f_FAPPLY])
val _ = proof "finite_map" "FUPDATE_EQ_FUNION" (fn () =>
  gen_tac >> Cases >>
  simp[GSYM fmap_EQ_THM,FDOM_FUPDATE,FAPPLY_FUPDATE_THM,FUNION_DEF] >>
  simp[EXTENSION])
val _ = proof "finite_map" "FDIFF_FUNION" (fn () =>
  rw[FDIFF_def, DRESTRICTED_FUNION] >>
  rw[fmap_eq_flookup] >>
  rw[FLOOKUP_DRESTRICT, FLOOKUP_FUNION] >> fs[] >>
  rw[FLOOKUP_DEF])
val _ = proof "finite_map" "FDIFF_FDOMSUB_INSERT" (fn () =>
  rw[fmap_eq_flookup,FDIFF_def,FLOOKUP_DRESTRICT,DOMSUB_FLOOKUP_THM] >>
  rw[] >> gvs[])
val _ = proof "finite_map" "FDIFF_BOUND" (fn () =>
  rw[FDIFF_def,fmap_eq_flookup,FLOOKUP_DRESTRICT] >>
  rw[] >> gvs[flookup_thm])
val _ = proof "finite_map" "TO_FLOOKUP" (fn () =>
  fs [SUBMAP_FLOOKUP_EQN,FLOOKUP_DEF,FRANGE_DEF,FEVERY_DEF]
  \\ fs [fmap_eq_flookup] \\ fs [FUN_EQ_THM])
end

local open pred_setTheory in
val _ = proof "pred_set" "DIFF_INTER2" (fn () =>
  RW_TAC std_ss [DIFF_DEF,INTER_DEF,EXTENSION]
  >> RW_TAC std_ss [GSPECIFICATION,LEFT_AND_OVER_OR])
val _ = proof "pred_set" "IMAGE_11" (fn () =>
  STRIP_TAC THEN SIMP_TAC (srw_ss()) [EQ_IMP_THM] THEN
  SRW_TAC [boolSimps.DNF_ss][EXTENSION, EQ_IMP_THM])
val _ = proof "pred_set" "FINITE_COUNT" (fn () =>
   Induct THENL
   [RW_TAC bool_ss [COUNT_ZERO, FINITE_EMPTY],
    RW_TAC bool_ss [COUNT_SUC, FINITE_INSERT]])
val _ = proof "pred_set" "COUNT_MONO" (fn () =>
    SRW_TAC [] [count_def, SUBSET_DEF, GSPECIFICATION]
 >> RW_TAC arith_ss [])
val _ = proof "pred_set" "BIGUNION_SING" (fn () =>
  SIMP_TAC bool_ss [EXTENSION, IN_BIGUNION, IN_INSERT, NOT_IN_EMPTY] THEN
  SIMP_TAC bool_ss [GSYM EXTENSION])
val _ = proof "pred_set" "partitions_inj" (fn () =>
  rw[partitions_thm]
  \\ rw[SET_EQ_SUBSET]
  \\ fs[SUBSET_DEF, EXISTS_UNIQUE_THM] \\ REV_FULL_SIMP_TAC(srw_ss())[])
val _ = proof "pred_set" "SING_partitions" (fn () =>
  rw[partitions_thm]
  \\ rw[EQ_IMP_THM]
  >- ( rw[SET_EQ_SUBSET] \\ rw[SUBSET_DEF] \\ fs[EXISTS_UNIQUE_THM] )
  >- ( strip_tac \\ fs[] )
  \\ simp[EXISTS_UNIQUE_THM])
val _ = proof "pred_set" "equivalence_same_part" (fn () =>
  rw[ALT_equivalence]
  \\ rw[Once FUN_EQ_THM, SimpRHS]
  \\ rw[EQ_IMP_THM])
end

local open realTheory in
val _ = proof "real" "add_rat" (fn () =>
  SRW_TAC [][ui, REAL_DIV_LZERO, REAL_DIV_ADD] THEN
  SRW_TAC [][REAL_ADD_RAT, REAL_MUL_COMM])
end

local open listTheory sortingTheory in
val _ = proof "sorting" "PART3_FILTER" (fn () =>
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
          List.app (fn (gn, g) => tac ("corpus/" ^ tn ^ "/" ^ gn) mk g) goals)
        [("simp", fn () => simp []), ("fs", fn () => fs []),
         ("gs", fn () => gs []), ("gvs", fn () => gvs []),
         ("rw", fn () => rw []),
         ("FULL_SIMP_TAC-arith", fn () => FULL_SIMP_TAC arith_ss [])]

(* ---------------------------------------------------------------------
   Run
   --------------------------------------------------------------------- *)
val all_cases = rev (!cases)
fun case_id (Case {id, ...}) = id

val _ = let
          val sorted = Listsort.sort String.compare (map case_id all_cases)
          fun dup (a :: (rest as b :: _)) = if a = b then SOME a else dup rest
            | dup _ = NONE
        in
          case dup sorted of
              SOME d => raise Fail ("bench: duplicate case ID " ^ d)
            | NONE => ()
        end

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

val target =
  case OS.Process.getEnv "DEVCMP_BENCH_TARGET_MS" of
      NONE => 0.025
    | SOME s => case Real.fromString s of
                    SOME ms => ms / 1000.0
                  | NONE => raise Fail ("bench: bad DEVCMP_BENCH_TARGET_MS " ^ s)

val timer = Timer.startCPUTimer ()
fun cpu () = let val {usr, sys} = Timer.checkCPUTimer timer
             in Time.toReal usr + Time.toReal sys end
fun repeat 0 _ = ()
  | repeat n f = (f (); repeat (n - 1) f)
fun batch call =
  let
    fun go n = let val t0 = cpu ()
                   val () = repeat n call
                   val t = cpu () - t0
               in if t >= target then (n, t) else go (2 * n) end
  in go 1 end

val _ = PolyML.fullGC ()
val _ = List.app
          (fn Case {id, input, run, call} =>
              (out ("BEGIN " ^ id);
               out ("IN " ^ id ^ " " ^ one_line input);
               out ("OUT " ^ id ^ " " ^ one_line (run ()));
               let val (n, t) = batch call
               in out ("TIME " ^ id ^ " " ^ Int.toString n ^ " " ^
                       Real.fmt (StringCvt.FIX (SOME 6)) t)
               end))
          selected
val _ = out ("DONE " ^ Int.toString (length selected))
