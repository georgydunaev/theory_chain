(* theory_chain/Stage00/workshop/translate_first_theorem.ML: the first theorem as theorems of Stage00. Load
   after first_theorem.ML, ../kernel.ML, ../translator.ML and to_stage00.ML. *)
val stage00_theorems = List.map (fn (name, th) => (name, to_stage00 name th)) FirstTheorem.all_theorems;
