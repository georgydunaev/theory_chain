(* theory_chain/SetTheory/stage_checkers_test.ML: what the rules for the checker of Stage01, Stage02 and Stage03 prove, and
   for Stage01 a small proof that uses an axiom of set theory. Load after stage_checkers.ML and ../Stage01/kernel_test.ML (check, finish). For Stage04 see stage04_checker_test.ML. *)
functor CheckRules (val stage : int val Provable : Terms.term) =
struct
  structure C = StageChecker (structure Before = Stage03 structure S = Stage04 val definitions = [] val stage = stage)
  local
    open Terms Stage04 C Names CodeNames QuantifierNames ProgramNames CheckerNames
    val [l, x] = List.map Variable ["k.l", "k.x"]
    val rules = List.nth (StageRules.all_rules, stage - 1)
    val proved = Clauses.Least (List.map rule_clause rules)
    val th = rules_are_correct
  in
    val () = check ("what the rules for Stage0" ^ Int.toString stage ^ " prove is provable in this stage") (List.null (assumptions th) andalso
      statement th = every ["k.l", "k.x"] (chain [Set l, Set x, In (Ordered (number 8, Ordered (l, x)), proved)] (In (Ordered (l, x), Provable))))
  end
end;
structure One = CheckRules (val stage = 1 val Provable = SequentNames.Stage01Theorems Names.AllSets (AxiomNames.SetAxioms Names.AllSets));
structure Two = CheckRules (val stage = 2 val Provable = ReplacementNames.Stage02Theorems Names.AllSets (AxiomNames.SetAxioms Names.AllSets));
structure Three = CheckRules (val stage = 3 val Provable = LeibnizNames.Stage03Theorems Names.AllSets (AxiomNames.SetAxioms Names.AllSets));
structure CT = Checker (structure Before = Stage03 structure S = Stage04 val definitions = []);
val _ =
  let
    open Terms Stage04 Names CodeNames QuantifierNames ProgramNames ProofNames CheckerNames
    val rules = StageRules.stage01_rules
    (* the axiom of the empty set: (exists e (e is a set and (all i (not (i in e))))) *)
    val (i, k, e) = (Number 0, Number 1, Number 2)
    fun to (p, q) = with_number (2, [p, q])
    fun no p = to (p, Pair_tree (Number 0, Nothing))
    fun all (i, p) = with_number (4, [i, p])
    fun member (i, j) = with_number (3, [i, j])
    val goal = no (all (e, no (no (to (no (all (k, no (member (e, k)))), no (all (i, no (member (i, e)))))))))
    (* the last step first: the empty list is a list; this is an axiom; so it is provable *)
    val steps = steps_tree rules [(40, [nil_tree, goal]), (44, [e, k, i]), (22, [])]
    val (fact, rest) = (with_number (8, [nil_tree, goal]), list_tree [with_number (9, [goal]), with_number (4, [nil_tree])])
    val (_, run) = CT.checker_result rules steps
    val th = One.C.by_checker (CT.checker_law rules) (steps, nil_tree, goal, rest) run
    fun test name th p = check ("checker for Stage01: " ^ name) (List.null (assumptions th) andalso statement th = p)
  in
    test "it accepts a proof of the axiom of the empty set" run
      (In (Triple (coded (checker rules), tree_term steps, tree_term (cons_tree (fact, rest))), Results));
    test "so this is provable from the axioms of set theory" th
      (In (Ordered (tree_term nil_tree, tree_term goal), SequentNames.Stage01Theorems AllSets (AxiomNames.SetAxioms AllSets)));
    finish ()
  end;
