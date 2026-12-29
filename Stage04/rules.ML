(* theory_chain/Stage04/rules.ML: derived rules of Stage04. Load after kernel.ML. Untrusted: each step is made by S. *)
functor TermRules (S : STAGE04) :
sig
  val and_intro : S.theorem -> S.theorem -> S.theorem          (* from p and q: (p and q) *)
  val and_left : S.theorem -> S.theorem
  val and_right : S.theorem -> S.theorem
  val anything : Terms.formula -> S.theorem -> S.theorem       (* q; from falsity: q *)
  val or_left : S.theorem -> Terms.formula -> S.theorem        (* from p: (p or q) *)
  val or_right : Terms.formula -> S.theorem -> S.theorem       (* from q: (p or q) *)
  val or_elim : S.theorem -> S.theorem -> S.theorem -> S.theorem     (* from (p or q), (p -> r) and (q -> r): r *)
  (* (t, x, p), from p[t/x]: (exists x p), if t is free for x in p *)
  val exists_intro : Terms.term * Terms.variable * Terms.formula -> S.theorem -> S.theorem
  (* from (exists x p) and from r: r, without the assumption p, if x is not free in r and in the other assumptions for r *)
  val exists_elim : S.theorem -> S.theorem -> S.theorem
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
  fun anything q bot = by_contradiction q bot
  fun or_left a q = let val np = Not (statement a) in discharge np (anything q (use a (assume np))) end
  fun or_right p b = discharge (Not p) b
  fun or_elim c a b = case (statement a, statement b) of
      (Implies (p, r), Implies _) =>
        let val nr = assume (Not r)
            val not_p = discharge p (use (use (assume p) a) nr)
        in by_contradiction r (use (use (use not_p c) b) nr) end
    | _ => raise Fail "or_elim: a premise of another form"
  fun all_elim t a = case statement a of
      Forall (x, p) => use a (instantiation (t, x, p)) | _ => raise Fail "all_elim: not a formula (all x p)"

  fun exists_intro (t, x, p) a =
    let val h = Forall (x, Not p) in discharge h (use a (all_elim t (assume h))) end
  fun exists_elim c b = case statement c of
      Implies (Forall (x, Implies (p, False)), False) =>
        let val r = statement b
        in by_contradiction r (use (generalisation x (discharge p (use b (assume (Not r))))) c) end
    | _ => raise Fail "exists_elim: a premise of another form"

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
