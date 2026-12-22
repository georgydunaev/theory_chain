(* theory_chain/Stage00/workshop/translate_first_theorem.ML: the first theorem, and the existence of the
   classes that it speaks about, as theorems of Stage00. Load after first_theorem.ML, ../kernel.ML,
   ../translator.ML and to_stage00.ML. *)
val existence_in_stage00 = List.map (fn (name, th) => (name, to_stage00 ("exists_" ^ name) th)) FirstTheorem.existence;
val first_theorem_in_stage00 = to_stage00 "translated_theorem" FirstTheorem.theorem;
