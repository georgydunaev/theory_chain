(* theory_chain/Stage00/workshop/replacement/theorem.ML: the theorems for the kernels. Load after proof.ML. *)
structure Definitions = DefinitionsOf (open Logic);
structure Theorem =
struct
  (* for each relation: a class with its definition exists. Otherwise the theorems could be about nothing *)
  val all_theorems = Definitions.existence () @ Definitions.about_the_classes
    [("replacement", Proof.replacement), ("stage02_to_stage01", Proof.stage02_to_stage01),
     ("stage02_to_stage00", Proof.stage02_to_stage00)]
end;
