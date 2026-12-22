(* theory_chain/Stage00/workshop/translate_small.ML: small theorems of BASE as theorems of Stage00.
   Load after inductive.ML, ../kernel.ML ../translator.ML and to_stage00.ML. *)
val _ = to_stage00 "empty_is_set" (BaseTrees.theorem BasePairs.empty_is_set);
val _ = to_stage00 "pair_of_sets_is_set" (BaseTrees.theorem BasePairs.upair_set);
val _ = to_stage00 "ordered pair is a set" (BaseTrees.theorem BasePairs.pair_set);
val _ = to_stage00 "pair_injective" (BaseTrees.theorem BasePairs.pair_inj);
val _ = to_stage00 "node_is_code" (BaseTrees.theorem Inductive.node_is_code);
