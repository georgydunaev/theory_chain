(* theory_chain/Stage00/workshop/deduction_propositional/theorem.ML: the theorems for the kernels. Load after proof.ML. *)
structure Definitions = DefinitionsOf (open Logic);
structure Theorem =
struct
  val all_theorems = Definitions.existence () @ List.map Definitions.about_the_classes [("deduction", Proof.deduction)]
end;
