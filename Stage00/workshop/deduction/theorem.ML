(* theory_chain/Stage00/workshop/deduction/theorem.ML: the theorems for the kernels. Load after proof.ML. *)
structure Definitions = DefinitionsOf (open Logic);
structure Theorem =
struct
  (* for each relation: a class with its definition exists. Otherwise the theorems could be about nothing *)
  val all_theorems = Definitions.existence () @ Definitions.about_the_classes
    [("implication_exists", Proof.implication_exists), ("stage01_to_stage00", Proof.stage01_to_stage00),
     ("nothing_new", Proof.nothing_new)] @
    (* the invariants of Ff and Su, apart from the others: theorems that are proved together share all premises *)
    Definitions.about_the_classes [("substitution_exists", Proof.substitution_exists),
     ("substitution_unique", Proof.substitution_unique), ("not_free_unchanged", Proof.not_free_unchanged)]
end;
