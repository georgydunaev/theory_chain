(* theory_chain/SetTheory/stage03_checker_test.ML: the theorem about the checker for the rules of Stage03, a small proof that the
   checker accepts, and what follows from that. Load after stage_checkers.ML and ../Stage01/kernel_test.ML (check, finish). *)
structure CT = Checker (structure Before = Stage03 structure S = Stage04 val definitions = []);
structure ST = StageChecker (structure Before = Stage03 structure S = Stage04 val definitions = [] val stage = 3);
val _ =
  let
    open Terms Stage04 ST Names CodeNames QuantifierNames LeibnizNames ProgramNames ProofNames CheckerNames
    fun test name th p = check ("checker for Stage03: " ^ name) (List.null (assumptions th) andalso statement th = p)
    val rules = StageRules.stage03_rules
    val law = CT.checker_law rules
    val [s, st, y, l, x] = List.map Variable ["s", "k.s", "k.y", "k.l", "k.x"]
    val Provable = Stage03Theorems AllSets s
    val run_of = coded (checker rules)

    (* a proof of ((i = j) -> ((i in i) -> (j in j))), where the variables i, j, and k in (i = j), are the sets 0, 1 and 2.
       A step: the number of the rule, and values for its variables; the last step first *)
    val (i, j, k) = (Number 0, Number 1, Number 2)
    val bottom = Pair_tree (Number 0, Nothing)
    fun to (p, q) = Pair_tree (Number 2, Pair_tree (p, q))
    fun member (i, j) = Pair_tree (Number 3, Pair_tree (i, j))
    fun no p = to (p, bottom)
    val (one, two) = (to (member (k, i), member (k, j)), to (member (k, j), member (k, i)))
    val same = Pair_tree (Number 4, Pair_tree (k, no (to (one, no two))))
    val (p, p') = (member (i, i), member (j, j))
    val goal = to (same, to (p, p'))
    fun list ts = List.foldr cons_tree nil_tree ts
    fun tuple ts = case ts of [] => Nothing | [t] => t | t :: ts => Pair_tree (t, tuple ts)
    fun numbered (n, ts) = Pair_tree (Number n, tuple ts)
    (* the empty list is a list; (j in j) is (i in i) with i replaced by j; the rule of Leibniz *)
    val steps = list (List.map numbered [(51, [nil_tree, k, i, j, p, p']), (48, [i, j]), (22, [])])
    val (fact, rest) = (numbered (8, [nil_tree, goal]), List.map numbered [(10, [i, j, p, p']), (4, [nil_tree])])
    val (_, run) = CT.checker_result rules steps
    val th = by_checker law (steps, nil_tree, goal, list rest) run
  in
    test "what it accepts is provable in Stage03" (accepted law)
      (every ["s", "k.s", "k.y", "k.l", "k.x"] (chain [Set st, Set y, Set l, Set x, In (Triple (run_of, st, y), Results),
        In (Ordered (Ordered (number 8, Ordered (l, x)), y), Listed)] (In (Ordered (l, x), Provable))));
    test "it accepts a proof of (i = j -> (i in i -> j in j))" run
      (In (Triple (run_of, tree_term steps, tree_term (list (fact :: rest))), Results));
    test "so (i = j -> (i in i -> j in j)) is provable" th (Forall ("s", In (Ordered (tree_term nil_tree, tree_term goal), Provable)));
    finish ()
  end;
