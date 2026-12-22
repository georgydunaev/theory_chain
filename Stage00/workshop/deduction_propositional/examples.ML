(* theory_chain/Stage00/workshop/deduction_propositional/examples.ML: small cases that test the coded definitions.
   Load after theorem.ML. *)
structure Examples =
struct
  local
    open BaseLanguage BasePairs BaseInference Inductive Logic
    structure D = BaseTrees
    val i = Atom (v "i")
    val i_is_letter = mem (v "i") w
    val facts = [D.assume i_is_letter, D.assume a_is_formula]
  in
    val _ = Definitions.examples ["i"] [i_is_letter]
      [("(a -> (i -> a)) is provable from s", Meta ("Ps", [code (To (Var a, To (i, Var a)))]), #2 (#k (Hilbert.logic Ps Fm facts) (Var a) i)),
       (* a is an assumption in s2, so it is provable from s2 *)
       ("a is provable from s2", Meta ("Pt", [a]),
         mps (use_rule Pt "assumption" [] [a]) [D.assume a_is_formula, ground [at [a] (D.assume one_more), D.refl a] (mem a s2)]),
       ("the empty list is no formula", neg (Meta ("Fm", [code Nil])),
         discharge (Meta ("Fm", [code Nil])) (fn h => cases Fm [] [Nil] [] h Bot (fn _ => fn _ => fn _ => raise BASE "possible")))]
  end
end;
