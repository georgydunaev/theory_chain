(* theory_chain/Stage00/workshop/footprint.ML: a kernel of BASE that also records which axioms a theorem
   uses. run.sh loads it directly after base_pedestal.ML if FOOTPRINT=1. Every step is done by the real
   kernel; the names of the axioms are only carried along. *)
structure BasePedestal =
struct
  local
    structure K = BasePedestal
    fun join xs ys = xs @ List.filter (fn y => not (List.exists (fn x => x = y) xs)) ys
  in
    type thm = K.thm * string list
    fun concl (th, _) = K.concl th
    fun axiom name = (K.axiom name, [name])
    fun mp (a, xs) (b, ys) = (K.mp a b, join xs ys)
    fun gen x (th, xs) = (K.gen x th, xs)
    fun inst_term x t (th, xs) = (K.inst_term x t th, xs)
    fun inst_meta m ps p (th, xs) = (K.inst_meta m ps p th, xs)
    (* a theorem that counts as one principle, under its own name *)
    fun principle name ((th, _) : thm) : thm = (th, [name])
    val principles = ["pairing", "empty_set"]
    fun axioms_of ((_, xs) : thm) =
      List.filter (fn n => List.exists (fn m => m = n) xs) (List.map #1 (BaseLanguage.logic_axioms @ BaseLanguage.axioms) @ principles)
  end
end;
