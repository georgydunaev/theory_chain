(* prints the axioms of BASE that the theorems use; run with FOOTPRINT=1, after first_theorem.ML *)
val _ = List.app (fn (name, th) =>
    print ("\n@@" ^ name ^ ": " ^ String.concatWith ", " (BasePedestal.axioms_of th) ^ "\n"))
  ([("translated_theorem", FirstTheorem.theorem)] @
   [("existence of the classes, union over all", List.foldl (fn ((_, (th, xs)), (_, ys)) => (th, xs @ ys)) (FirstTheorem.theorem) FirstTheorem.existence),
    ("pair_of_sets_is_set", BaseTrees.theorem BasePairs.pair_set), ("empty_is_set", BaseTrees.theorem BasePairs.empty_is_set),
    ("different_tags", BaseTrees.theorem Inductive.singletons_differ),
    ("pair_injective", BaseTrees.theorem BasePairs.pair_inj), ("node_is_code", BaseTrees.theorem Inductive.node_is_code)]);
