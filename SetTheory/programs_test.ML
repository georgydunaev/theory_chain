(* theory_chain/SetTheory/programs_test.ML: the statements of programs.ML, a program that ends, and one that never ends. Load after
   programs.ML and ../Stage01/kernel_test.ML (check, finish). *)
structure PT = Programs (structure Before = Stage03 structure S = Stage04 val definitions = []);
val _ =
  let
    open Terms Stage04 PT.M Names PT.M.H CodeNames QuantifierNames ProgramNames PT
    fun test name th p = check ("programs: " ^ name) (List.null (assumptions th) andalso statement th = p)
    fun result (f, x, y) = In (Triple (f, x, y), Results)
    (* ---- the program that turns (a, b) into (b, a) ---- *)
    val pair_sets = [pair_set (a, k), pair_set (k, a), assume (Set a), assume (Set k), no_parts_set]
    val (first, second) = ((3, []) : int * term list, (4, []) : int * term list)
    val known = program_set pair_sets first :: program_set pair_sets second :: pair_sets
    val pair = Ordered (a, k)
    fun runs clause ts (f, x, y) known = by (closed_by results clause ts :: pair_set (x, y) :: pair_set (f, Ordered (x, y)) :: known) (gives (f, x, y))
    val swap_set = program_set known (2, [Second, First])
    val swapped = runs 2 [Second, First, pair, k, a] (Two (Second, First), pair, Ordered (k, a))
      (runs 4 [a, k] (Second, pair, k) known :: runs 3 [a, k] (First, pair, a) known :: swap_set :: known)
    val hyps = Clauses.hypotheses ev clauses
    (* ---- the program that runs its input with itself as input: for itself it has no result ---- *)
    val (copy, run) = ((2, [Same_input, Same_input]), (7, []))
    val Loop = Then (Two (Same_input, Same_input), Run)
    val sets = [program_set [] (0, []), program_set [] run]
    val copy_set = program_set sets copy
    val loop = (5, [Two (Same_input, Same_input), Run])
    val loop_set = program_set (copy_set :: sets) loop
    val endless = by_recursion (Loop, loop_set) (fn (x, _) => Not (Equal (x, Loop))) (fn (x, y) => fn inner => fn known =>
      let val e = assume (Equal (x, Loop))
          val th = with_meaning ["k.a", "k.b"] (copy_set :: sets @ known) loop (x, y) (fn [r] => (fn known =>
            with_meaning ["k.c", "k.d"] known copy (x, r) (fn [r1, s1] => (fn known =>
              with_meaning ["k.e", "k.g"] known run (r, y) (fn [p, a] => (fn known =>
                let
                  val left = Q.transitive (by (law_for (0, []) (x, r1) :: known) (Equal (r1, x))) e
                  val right = Q.transitive (by (law_for (0, []) (x, s1) :: known) (Equal (s1, x))) e
                  val same = Q.transitive (turn (by known (Equal (r, Ordered (r1, s1))))) (by known (Equal (r, Ordered (p, a))))
                  val same = by (pair_parts (r1, s1) (p, a) :: same :: known) (And (Equal (r1, p), Equal (s1, a)))
                  val (p_is, a_is) = (Q.transitive (turn (and_left same)) left, Q.transitive (turn (and_right same)) right)
                  val runs_loop = Q.replace [turn p_is] (by known (In (Triple (p, a, y), gd))) (In (Triple (Loop, a, y), gd))
                in by (values inner [a, y] :: runs_loop :: a_is :: known) False end) | _ => raise Fail "run")) | _ => raise Fail "copy")) | _ => raise Fail "loop")
      in discharge (Equal (x, Loop)) th end)
  in
    test "(b, a) from (a, b)" (given (hyps @ [Set a, Set k]) swapped) (chain (hyps @ [Set a, Set k]) (gives (Two (Second, First), pair, Ordered (k, a))));
    test "a program that never ends" endless (every ["pr.x", "pr.y"] (chain [Set (v "pr.x"), Set (v "pr.y"),
      result (Loop, v "pr.x", v "pr.y")] (Not (Equal (v "pr.x", Loop)))));
    test "at most one result" at_most_one_result (every ["f", "x", "y", "z"] (chain (List.map Set [f, x, y, z])
      (Implies (result (f, x, y), Implies (result (f, x, z), Equal (y, z))))));
    test "a property of all results" recursion (Forall ("gd", Implies (Forall ("t", Implies (In (t, ResultsIn gd), In (t, gd))),
      Forall ("t", Implies (In (t, Results), In (t, gd))))));
    finish ()
  end;
