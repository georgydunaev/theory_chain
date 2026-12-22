(* theory_chain/Stage00/workshop/examples.ML: small cases that test the coded definitions. Load after
   first_theorem.ML. a and b are codes of propositional letters. *)
structure Examples =
struct
  local
    open BaseLanguage BasePairs BaseInference Inductive Logic Translation
    structure D = BaseTrees
    val hs = [mem (v "a") w, mem (v "b") w]
    val facts = List.map D.assume hs
    val (a, b) = (Atom (v "a"), Atom (v "b"))
    fun theorem name goal th =
      if D.concl th <> goal then raise BASE ("example: another statement, " ^ name) else
      (ignore (Definitions.conclude [] (lemma (generalise ["a", "b"] hs th))); print ("\n@@example " ^ name ^ "\n"))
    fun becomes name u u2 = theorem name (tr (code u) (code u2)) (translate [] facts u)
    fun not_becomes name u u2 =
      let val h = tr (code u) (code u2)
      in theorem name (Imp (h, Bot)) (D.impI h (cases Tr [] [u, u2] facts (D.assume h) Bot (fn _ => fn _ => fn _ => raise BASE ("possible: " ^ name)))) end
  in
    val _ = becomes "true becomes (_|_ -> _|_)" Truth (To (Falsum, Falsum))
    val _ = becomes "(not a) becomes (a -> _|_)" (Neg a) (To (a, Falsum))
    val _ = becomes "(a and b) becomes ((a -> (b -> _|_)) -> _|_)" (Con (a, b)) (To (To (a, To (b, Falsum)), Falsum))
    val _ = becomes "(a or b) becomes ((a -> _|_) -> b)" (Dis (a, b)) (To (To (a, Falsum), b))
    val _ = becomes "((not true) or a) becomes (((( _|_ -> _|_) -> _|_) -> _|_) -> a)" (Dis (Neg Truth, a))
              (To (To (To (To (Falsum, Falsum), Falsum), Falsum), a))
    val _ = becomes "(a -> _|_) is unchanged" (To (a, Falsum)) (To (a, Falsum))
    val _ = not_becomes "true does not become _|_" Truth Falsum
    val _ = not_becomes "(not a) is not left as it is" (Neg a) (Neg a)
    val _ = not_becomes "(a and b) is not left as it is" (Con (a, b)) (Con (a, b))
    val _ = not_becomes "(a or b) does not become _|_" (Dis (a, b)) Falsum
    val _ = not_becomes "(a or b) does not become (a -> b)" (Dis (a, b)) (To (a, b))
  end
end;
