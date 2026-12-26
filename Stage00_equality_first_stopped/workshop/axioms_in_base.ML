(* theory_chain/Stage00/workshop/axioms_in_base.ML: the axioms of Stage00 are theorems of BASE. This guards
   against an axiom that is written wrongly. Load after ../kernel.ML. The condition of comprehension is a
   metavariable of BASE there. *)
local
  structure B = BaseLanguage
  fun to_base (p : Language.formula) : B.form =
    case p of
      Language.False => B.Bot
    | Language.In ("x", "condition") => B.Meta ("Cond", [B.v "x"])     (* stands for a condition on x *)
    | Language.In (a, b) => B.In (B.v a, B.v b)
    | Language.Implies (p, q) => B.Imp (to_base p, to_base q)
    | Language.Forall (x, p) => B.all x (to_base p)
    | Language.Defined _ => raise B.BASE "the axioms contain no defined name"
  open BasePairs
  structure D = BaseTrees
  val ext = D.axiom "extensionality"
  val (a, b, x) = (B.v "a", B.v "b", B.v "x")
  (* in the axiom of pairing "=" is replaced by "the same elements" *)
  val same_is_equal =
    let
      val same = B.all "x" (B.iff (B.mem x a) (B.mem x b))
      val refl = BaseTableau.by [] [] (B.all "x" (B.iff (B.mem x a) (B.mem x a)))
      val there = D.subst "m" (B.all "x" (B.iff (B.mem x a) (B.mem x (B.v "m")))) (D.assume (B.eq a b)) refl
    in D.allI "a" (D.allI "b" (D.conjI (D.impI (B.eq a b) there) (D.impI same (D.impE (at [a, b] ext) (D.assume same))))) end
in
  val _ =
    let
      val c = B.v "c"
      val same = B.all "x" (B.iff (B.mem x a) (B.mem x b))
      val equal = D.impE (at [a, b] ext) (D.assume same)
      val moved = D.subst "m" (B.mem (B.v "m") c) equal (D.assume (B.mem a c))
      val th = D.allI "a" (D.allI "b" (D.impI same (D.allI "c" (D.impI (B.mem a c) moved))))
    in if BasePedestal.concl (D.theorem th) = to_base (Kernel.statement Kernel.extensionality)
       then print "\n@@Stage00 axiom extensionality is a theorem of BASE\n" else raise B.BASE "extensionality" end
  (* a goal (exists x. p), proved with the class t for x *)
  fun prove_with name t facts th =
    let
      val goal = to_base (Kernel.statement th)
      val body = case goal of B.Imp (B.All (B.Imp (p, B.Bot)), B.Bot) => p | _ => raise B.BASE name
      val inside = BaseTableau.by [] facts (B.instantiate t body)
      val proof = D.theorem (D.exI "m" (B.instantiate (B.v "m") body) t inside)
    in if BasePedestal.concl proof = goal then print ("\n@@Stage00 axiom " ^ name ^ " is a theorem of BASE\n")
       else raise B.BASE name end
  val _ = prove_with "empty_set" B.empty [empty_is_set] Kernel.empty_set
  val _ =
    let
      val F = B.Meta ("Cond", [x])
      val th = Kernel.comprehension ("a", "x", Language.In ("x", "condition"))
    in prove_with "comprehension" (B.class "x" F) [] th end
  val _ =
    let
      val goal = to_base (Kernel.statement Kernel.pairing)
      val (sa, sb) = (D.assume (B.set a), D.assume (B.set b))
      val pair_is_set = D.impE (D.impE (at [a, b] upair_set) sa) sb
      fun same s t = B.all "v0" (B.iff (B.mem (B.v "v0") s) (B.mem (B.v "v0") t))
      val eq_a = at [x, a] same_is_equal
      val eq_b = at [x, b] same_is_equal
      val members = D.allI "x" (BaseTableau.by [] [D.assume (B.set a), D.assume (B.set b),
          D.impI (B.eq x a) (D.impE (D.conjE1 eq_a) (D.assume (B.eq x a))), D.impI (same x a) (D.impE (D.conjE2 eq_a) (D.assume (same x a))),
          D.impI (B.eq x b) (D.impE (D.conjE1 eq_b) (D.assume (B.eq x b))), D.impI (same x b) (D.impE (D.conjE2 eq_b) (D.assume (same x b)))]
          (B.iff (B.mem x (B.upair a b)) (B.disj (same x a) (same x b))))
      fun body p = B.conj (B.set p) (B.all "x" (B.iff (B.mem x p) (B.disj (same x a) (same x b))))
      val th = D.exI "p" (body (B.v "p")) (B.upair a b) (D.conjI pair_is_set members)
      val th = D.allI "a" (D.allI "b" (D.impI (B.set a) (D.impI (B.set b) th)))
    in if BasePedestal.concl (D.theorem th) = goal then print "\n@@Stage00 axiom pairing is a theorem of BASE\n" else raise B.BASE "pairing" end
end;
