(* theory_chain/Stage03/kernel.ML: the kernel of Stage03. Load after ../Stage02/kernel.ML. Trusted: this whole file
   and the kernels of Stage00, Stage01 and Stage02.

   Stage03 is Stage02 with one more axiom scheme: variables for equal classes can be exchanged (the law of Leibniz).
   Here (x = y) is not a symbol: it is the formula "x and y have the same elements". Stage00/workshop/equality proves
   in Stage00 that the scheme is safe: what it proves is a theorem of Stage02 already. *)

signature STAGE03 =
sig
  include STAGE02
  (* (k, x, y) (p, p'): ((all k ((k in x) iff (k in y))) -> (p -> p')), without assumptions, if k is neither x nor y,
     and p' is p with some free occurrences of x replaced by y, none of them inside (all x ...) or (all y ...).
     Nothing is replaced in a defined name d(x, ...): see equality.ML *)
  val equal : Language.variable * Language.variable * Language.variable -> Language.formula * Language.formula -> theorem
end;

structure Stage03 :>
sig
  include STAGE03
  val stage02 : Stage02.theorem -> theorem                   (* the same assumptions and formula *)
end =
struct
  open Language RulesOfStage02
  fun stage02 th = Theorem (Stage02.assumptions th, Stage02.statement th)

  (* the four clauses in THEOREM.md *)
  fun exchanged (x, y) (p, p') =
    let fun becomes (a, a') = a' = a orelse (a = x andalso a' = y) in
      p = p' orelse
      (case (p, p') of
         (In (a, b), In (a', b')) => becomes (a, a') andalso becomes (b, b')
       | (Implies (q, r), Implies (q', r')) => exchanged (x, y) (q, q') andalso exchanged (x, y) (r, r')
       | (Forall (k, q), Forall (k', q')) => k = k' andalso k <> x andalso k <> y andalso exchanged (x, y) (q, q')
       | _ => false)
    end
  fun equal (k, x, y) (p, p') =
    if k = x orelse k = y then raise Fail "equal: the bound variable is one of the two classes"
    else if exchanged (x, y) (p, p') then
      Theorem ([], Implies (Forall (k, Iff (In (k, x), In (k, y))), Implies (p, p')))
    else raise Fail "equal: the second formula does not come from the first one by an allowed exchange"
end;
