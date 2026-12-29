(* theory_chain/Stage00/workshop/equality/theorem.ML: the theorems for the kernels. Load after proof.ML. *)
structure Definitions = DefinitionsOf (open Logic);
structure Theorem =
struct
  (* for each relation: a class with its definition exists. Otherwise the theorems could be about nothing *)
  val all_theorems = Definitions.existence () @ Definitions.about_the_classes
    [("equal_variables", Proof.equal_variables), ("stage03_to_stage02", Proof.stage03_to_stage02)]
end;
