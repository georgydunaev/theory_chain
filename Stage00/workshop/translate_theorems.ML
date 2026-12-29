(* theory_chain/Stage00/workshop/translate_theorems.ML: the theorems of theorem.ML as theorems of Stage00. Load
   after theorem.ML, ../kernel.ML, ../translator.ML and to_stage00.ML. *)
(* Equal parts of the proofs are stored once: the long proofs then need a small part of the memory. *)
val _ = PolyML.shareCommonData (BaseTrees.history, Theorem.all_theorems);
val stage00_theorems = List.map (fn (name, th) => (name, to_stage00 name th)) Theorem.all_theorems;
