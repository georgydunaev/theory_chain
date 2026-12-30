(* theory_chain/SetTheory/stage00_checker_test.ML: the checker for the rules of Stage00. What it accepts is a theorem of Stage00, and it accepts
   a proof of each theorem. And a small proof that uses an axiom of set theory. Load after stage_complete.ML and
   ../Stage01/kernel_test.ML (check, finish). *)
structure C0 = StageChecker (structure Before = Stage03 structure S = Stage04 val definitions = [] val stage = 0);
structure K0 = StageComplete (structure Before = Stage03 structure S = Stage04 val definitions = [] val stage = 0);
structure CT0 = Checker (structure Before = Stage03 structure S = Stage04 val definitions = []);
structure CC0 = CompleteChecker (structure Before = Stage03 structure S = Stage04 val definitions = []);
val _ =
  let
    open Terms Stage04 Names CodeNames QuantifierNames ProgramNames ProofNames CheckerNames
    val rules = StageRules.stage00_rules
    val law = CT0.checker_law rules
    val [s, y, x, z, s', y'] = List.map Variable ["k.s", "k.y", "k.x", "k.z", "m.s", "m.y"]
    val Provable = Theorems AllSets (AxiomNames.SetAxioms AllSets, AllSets)
    val proved = Clauses.Least (List.map rule_clause rules)
    fun fact x = Ordered (number 21, x)
    fun every xs p = List.foldr Forall p xs fun chain ps q = List.foldr Implies q ps
    (* the axiom of the empty set: (exists e (e is a set and (all i (not (i in e))))) *)
    val (i, k, e) = (Number 0, Number 1, Number 2)
    fun to (p, q) = with_number (2, [p, q])
    fun no p = to (p, Pair_tree (Number 0, Nothing))
    fun all (i, p) = with_number (4, [i, p])
    fun member (i, j) = with_number (3, [i, j])
    val goal = no (all (e, no (no (to (no (all (k, no (member (e, k)))), no (all (i, no (member (i, e)))))))))
    (* the last step first: this is an axiom; so it is a theorem *)
    val steps = steps_tree rules [(29, [goal]), (33, [e, k, i])]
    val (last_fact, rest) = (with_number (21, [goal]), list_tree [with_number (9, [goal])])
    val (_, run) = CT0.checker_result rules steps
    fun test name th p = check ("checker for Stage00: " ^ name) (List.null (assumptions th) andalso statement th = p)
  in
    test "what the rules prove is a theorem of Stage00" C0.rules_are_correct
      (Forall ("k.x", chain [Set x, In (fact x, proved)] (In (x, Provable))));
    test "what it accepts is a theorem of Stage00" (C0.accepted law)
      (every ["k.s", "k.y", "k.x"] (chain [Set s, Set y, Set x, In (Triple (coded (checker rules), s, y), Results), In (Ordered (fact x, y), Listed)] (In (x, Provable))));
    test "the rules prove each theorem of Stage00" K0.rules_are_complete (Forall ("k.z", Implies (In (z, Provable), In (fact z, proved))));
    test "it accepts a proof of each theorem of Stage00" (K0.accepts (CC0.complete_law rules))
      (Forall ("k.z", Implies (In (z, Provable), Exists ("m.y", Exists ("m.s", And (Set y', And (Set s',
        And (In (Triple (coded (checker rules), s', y'), Results), In (Ordered (fact z, y'), Listed)))))))));
    test "it accepts a proof of the axiom of the empty set" run
      (In (Triple (coded (checker rules), tree_term steps, tree_term (cons_tree (last_fact, rest))), Results));
    test "so this is a theorem of Stage00" (C0.by_checker_for law (steps, [goal], rest) run) (In (tree_term goal, Provable));
    finish ()
  end;
