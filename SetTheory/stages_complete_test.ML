(* theory_chain/SetTheory/stages_complete_test.ML: see stage_complete_test.ML, to be loaded before. Here for Stage01 to Stage03. *)
structure One = CompleteStage (val stage = 1 val Provable = SequentNames.Stage01Theorems Names.AllSets (AxiomNames.SetAxioms Names.AllSets));
structure Two = CompleteStage (val stage = 2 val Provable = ReplacementNames.Stage02Theorems Names.AllSets (AxiomNames.SetAxioms Names.AllSets));
structure Three = CompleteStage (val stage = 3 val Provable = LeibnizNames.Stage03Theorems Names.AllSets (AxiomNames.SetAxioms Names.AllSets));
val () = finish ();
