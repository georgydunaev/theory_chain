(* theory_chain/Stage00/workshop/definition/theorem.ML: the theorems for the kernels. Load after proof.ML. *)
structure Definitions = DefinitionsOf (open Logic);
structure Theorem =
struct
  (* for each relation: a class with its definition exists. Otherwise the theorems could be about nothing *)
  val all_theorems = Definitions.existence () @ Definitions.about_the_classes
    [("translation_exists", Proof.translation_exists), ("translation_unique", Proof.translation_unique),
     ("translated_theorem", Proof.translated_theorem), ("nothing_new", Proof.nothing_new)]
end;
