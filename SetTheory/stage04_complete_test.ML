(* theory_chain/SetTheory/stage04_complete_test.ML: see stage_complete_test.ML, to be loaded before. Here for Stage04. *)
structure Four = CompleteStage (val stage = 4 val Provable = ExpressionNames.Stage04Theorems (StageRules.Letters, Names.AllSets) (AxiomNames.SetAxioms Names.AllSets));
val () = finish ();
