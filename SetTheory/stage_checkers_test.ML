(* theory_chain/SetTheory/stage_checkers_test.ML: what the rules for the checker of Stage01, Stage02 and Stage03 prove. Load
   after stage_checkers.ML and ../Stage01/kernel_test.ML (check, finish). For Stage04 see stage04_checker_test.ML. *)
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
      statement th = every ["s", "k.l", "k.x"] (chain [Set l, Set x, In (Ordered (number 8, Ordered (l, x)), proved)] (In (Ordered (l, x), Provable))))
  end
end;
structure One = CheckRules (val stage = 1 val Provable = SequentNames.Stage01Theorems Names.AllSets (Terms.Variable "s"));
structure Two = CheckRules (val stage = 2 val Provable = ReplacementNames.Stage02Theorems Names.AllSets (Terms.Variable "s"));
structure Three = CheckRules (val stage = 3 val Provable = LeibnizNames.Stage03Theorems Names.AllSets (Terms.Variable "s"));
val _ = finish ();
