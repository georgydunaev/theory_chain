(* theory_chain/SetTheory/stage04_checker_test.ML: the theorem about the checker for the rules of Stage04, a small proof that the
   checker accepts, and what follows from that. Load after stage_checkers.ML and ../Stage01/kernel_test.ML (check, finish). *)
structure CT = Checker (structure Before = Stage03 structure S = Stage04 val definitions = []);
structure ST = StageChecker (structure Before = Stage03 structure S = Stage04 val definitions = [] val stage = 4);
val _ =
  let
    open Terms Stage04 ST Names CodeNames QuantifierNames ExpressionNames AxiomNames ProgramNames ProofNames CheckerNames
    fun test name th p = check ("checker for Stage04: " ^ name) (List.null (assumptions th) andalso statement th = p)
    val rules = StageRules.stage04_rules
    val law = CT.checker_law rules
    val [st, y, l, x] = List.map Variable ["k.s", "k.y", "k.l", "k.x"]
    val Provable = Stage04Theorems (StageRules.Letters, AllSets) (SetAxioms AllSets)
    val run_of = coded (checker rules)

    (* a proof of ((i in {i | i in i}) iff (i is a set and (i in i))), where the variable i, and k in "i is a set", are the letters 0
       and 1. The last step first *)
    val (i, k) = (Number 0, Number 1)
    fun letter i = Pair_tree (Number 1, i)
    val (i', k') = (letter i, letter k)
    val bottom = Pair_tree (Number 0, Nothing)
    fun to (p, q) = with_number (2, [p, q])
    fun member (i, j) = with_number (3, [i, j])
    fun all (i, p) = with_number (4, [i, p])
    fun no p = to (p, bottom)
    fun conj (p, q) = no (to (p, no q))
    val p = member (i', i')
    val (one, two) = (member (i', with_number (7, [i', p])), conj (no (all (k', no (member (i', k')))), p))
    val goal = conj (to (one, two), to (two, one))
    (* the empty list is a list; the variable i is a term; so p is a formula; the law of class terms *)
    val steps = [(95, [nil_tree, i, p, k]), (62, [i', i']), (65, [i]), (81, [])]
    val facts = [(20, [nil_tree, goal]), (13, [bottom, p]), (13, [nil_tree, i']), (16, [nil_tree])]
    val (steps, fact :: rest) = (steps_tree rules steps, List.map with_number facts)
    val (_, run) = CT.checker_result rules steps
    val th = by_checker law (steps, nil_tree, goal, list_tree rest) run
  in
    test "what it accepts is provable in Stage04" (accepted law)
      (every ["k.s", "k.y", "k.l", "k.x"] (chain [Set st, Set y, Set l, Set x, In (Triple (run_of, st, y), Results),
        In (Ordered (Ordered (number 20, Ordered (l, x)), y), Listed)] (In (Ordered (l, x), Provable))));
    test "it accepts a proof of (i in {i | i in i}) iff (i is a set and i in i)" run
      (In (Triple (run_of, tree_term steps, tree_term (list_tree (fact :: rest))), Results));
    test "so this is provable" th (In (Ordered (tree_term nil_tree, tree_term goal), Provable));
    finish ()
  end;
