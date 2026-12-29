(* theory_chain/Stage04/rules.ML: derived rules of Stage04. Load after kernel.ML. Untrusted: each step is made by S. *)
functor TermRules (S : STAGE04) :
sig
  val and_intro : S.theorem -> S.theorem -> S.theorem          (* from p and q: (p and q) *)
  val and_left : S.theorem -> S.theorem
  val and_right : S.theorem -> S.theorem
  (* from (all x p): p[t/x], if the term t is free for x in p *)
  val all_elim : Terms.term -> S.theorem -> S.theorem
  (* (t, x, p), if t is free for x in p. Without assumptions, for the class {x | p}:
     ((t in {x | p}) -> (t is a set)), ((t in {x | p}) -> p[t/x]), ((t is a set) -> (p[t/x] -> (t in {x | p}))) *)
  val membership : Terms.term * Terms.variable * Terms.formula -> {set : S.theorem, condition : S.theorem, back : S.theorem}
end =
struct
  open Terms S
  fun use a f = modus_ponens a f
  fun by_contradiction p a = use (discharge (Not p) a) (double_negation p)       (* a: falsity, from (not p) *)
  fun parts a = case statement a of
      Implies (Implies (p, Implies (q, False)), False) => (p, q) | _ => raise Fail "not a formula (p and q)"
  fun and_intro a b =
    let val h = Implies (statement a, Not (statement b)) in discharge h (use b (use a (assume h))) end
  fun and_left a =
    let val (p, q) = parts a
    in by_contradiction p (use (discharge p (discharge q (use (assume p) (assume (Not p))))) a) end
  fun and_right a = let val (p, q) = parts a in by_contradiction q (use (discharge p (assume (Not q))) a) end
  fun all_elim t a = case statement a of
      Forall (x, p) => use a (instantiation (t, x, p)) | _ => raise Fail "all_elim: not a formula (all x p)"

  fun membership (t, x, p) =
    let
      val k = L.other_than (x :: variables_of_term t)
      val at_t = all_elim t (generalisation x (class_term (k, x, p)))
      val (inside, both) = case statement (and_left at_t) of Implies a => a | _ => raise Fail "membership"
      val (set, q) = case both of
          Implies (Implies (a, Implies (b, _)), _) => (a, b) | _ => raise Fail "membership"
      (* (exists a (t in a)) -> (exists b (t in b)): a is not in t *)
      fun renamed (a, b) =
        let
          fun element z = In (t, Variable z)
          val none = Forall (b, Not (element b))
          val none_a = generalisation a (all_elim (Variable a) (assume none))
        in discharge (Exists (a, element a)) (discharge none (use none_a (assume (Exists (a, element a))))) end
      val v = L.other_than (variables_of_term t)                     (* the bound variable of Set t *)
      val h = use (assume inside) (and_left at_t)
    in {set = discharge inside (use (and_left h) (renamed (k, v))),
        condition = discharge inside (and_right h),
        back = discharge (Set t) (discharge q (use (and_intro (use (assume (Set t)) (renamed (v, k))) (assume q)) (and_right at_t)))} end
end;
