(* theory_chain/SetTheory/stage01_checker_test.ML: the theorem about the checker for the rules of Stage01, a small proof that the
   checker accepts, and what follows from that. Load after stage01_checker.ML and ../Stage01/kernel_test.ML (check, finish). *)
structure CT = Checker (structure Before = Stage03 structure S = Stage04 val definitions = []);
structure ST = Stage01Checker (structure Before = Stage03 structure S = Stage04 val definitions = []);
val _ =
  let
    open Terms Stage04 ST Names CodeNames QuantifierNames SequentNames ProgramNames ProofNames CheckerNames
    fun test name th p = check ("checker for Stage01: " ^ name) (List.null (assumptions th) andalso statement th = p)
    val rules = Stage01Rules.stage01_rules
    val law = CT.checker_law rules
    val [s, st, y, l, x] = List.map Variable ["s", "k.s", "k.y", "k.l", "k.x"]
    val Provable = Stage01Theorems AllSets s
    val run_of = coded (checker rules)

    (* a proof of _|_ from the list with only _|_. A step: the number of the rule, and values for its variables; the last step first *)
    val bottom = Pair_tree (Number 0, Nothing)
    val only_bottom = cons_tree (bottom, nil_tree)
    fun list ts = List.foldr cons_tree nil_tree ts
    fun tuple ts = case ts of [] => Nothing | [t] => t | t :: ts => Pair_tree (t, tuple ts)
    fun numbered (n, ts) = Pair_tree (Number n, tuple ts)
    (* formula _|_; list nil; list (_|_); _|_ occurs in it; so it is provable from it *)
    val steps = [(35, [only_bottom, bottom]), (24, [bottom, nil_tree]), (23, [bottom, nil_tree]), (22, []), (0, [])]
    val facts = [(8, [only_bottom, bottom]), (5, [bottom, only_bottom]), (4, [only_bottom]), (4, [nil_tree]), (0, [bottom])]
    val steps = list (List.map numbered steps)
    val fact :: rest = List.map numbered facts
    val (_, run) = CT.checker_result rules steps
  in
    test "what it accepts is provable in Stage01" (accepted law)
      (every ["s", "k.s", "k.y", "k.l", "k.x"] (chain [Set st, Set y, Set l, Set x, In (Triple (run_of, st, y), Results),
        In (Ordered (Ordered (number 8, Ordered (l, x)), y), Listed)] (In (Ordered (l, x), Provable))));
    test "it accepts a proof of _|_ from the list (_|_)" run
      (In (Triple (run_of, tree_term steps, tree_term (list (fact :: rest))), Results));
    test "so _|_ is provable from the list (_|_)" (by_checker law (steps, only_bottom, bottom, list rest) run)
      (Forall ("s", In (Ordered (tree_term only_bottom, tree_term bottom), Provable)));
    finish ()
  end;
