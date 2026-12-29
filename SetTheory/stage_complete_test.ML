(* theory_chain/SetTheory/stage_complete_test.ML: for each theorem of each stage, the checker for the rules of this stage accepts
   a proof. Load after stage_complete.ML and ../Stage01/kernel_test.ML (check, finish). *)
structure CC = CompleteChecker (structure Before = Stage03 structure S = Stage04 val definitions = []);
functor CompleteStage (val stage : int val Provable : Terms.term) =
struct
  structure C = StageComplete (structure Before = Stage03 structure S = Stage04 val definitions = [] val stage = stage)
  local
    open Terms Stage04 Names CodeNames QuantifierNames ProgramNames ProofNames CheckerNames
    val [z, s, y] = List.map Variable ["k.z", "m.s", "m.y"]
    val rules = List.nth (StageRules.all_rules, stage - 1)
    val fact = Ordered (number (if stage = 4 then 20 else 8), z)
    val name = " Stage0" ^ Int.toString stage
    fun test text th p = check (text ^ name) (List.null (assumptions th) andalso statement th = Forall ("k.z", Implies (In (z, Provable), p)))
  in
    val () = test "the rules prove each theorem of" C.rules_are_complete (In (fact, Clauses.Least (List.map rule_clause rules)))
    val () = test "the checker accepts a proof of each theorem of" (C.accepts (CC.complete_law rules))
      (Exists ("m.y", Exists ("m.s", And (Set y, And (Set s, And (In (Triple (coded (checker rules), s, y), Results), In (Ordered (fact, y), Listed)))))))
  end
end;
structure One = CompleteStage (val stage = 1 val Provable = SequentNames.Stage01Theorems Names.AllSets (AxiomNames.SetAxioms Names.AllSets));
structure Two = CompleteStage (val stage = 2 val Provable = ReplacementNames.Stage02Theorems Names.AllSets (AxiomNames.SetAxioms Names.AllSets));
structure Three = CompleteStage (val stage = 3 val Provable = LeibnizNames.Stage03Theorems Names.AllSets (AxiomNames.SetAxioms Names.AllSets));
structure Four = CompleteStage (val stage = 4 val Provable = ExpressionNames.Stage04Theorems (StageRules.Letters, Names.AllSets) (AxiomNames.SetAxioms Names.AllSets));
val () = finish ();
