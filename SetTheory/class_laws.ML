(* theory_chain/SetTheory/class_laws.ML: laws of the coded Stage01 that the theorem about class terms needs. Load after
   expressions.ML. Untrusted: each step is made by S.

   Each law is about variables for formulas (k.d, k.e, k.u and so on), because codes of longer formulas are large terms. *)
functor ClassLaws (structure Before : STAGE03 structure S : STAGE04 where type stage03 = Before.theorem
                   val definitions : Kernel.theorem list) =
struct
  structure Laws = LeibnizLaws (structure Before = Before structure S = S val definitions = definitions)
  open Terms S Laws.M.H.Tools.Rules Laws.M Names Laws.M.H QuantifierNames SequentNames ReplacementNames LeibnizNames ExpressionNames Laws
  val formulas_here = List.map (fn t => In (t, f))
  fun nf_of (z, t) = In (Ordered (z, t), nf)
  fun use_law th ts known goal = by (values th ts :: known) goal
  fun conj (c, d) = negation (T (c, negation d))
  fun exists (i, c) = negation (A (i, negation c))

  (* ---- not free, put, and equivalence, for a formula as it is written, from what is known about its parts V t ---- *)
  val nf_bottom = law ["k.z"] [In (z, w)] (fn known =>
    by (closed_by not_free 0 [z] :: pair_set (z, Bottom) :: set_of bottom_in :: sets_of [z] @ known) (nf_of (z, Bottom)))
  val nf_to = law ["k.z", "k.d", "k.e"] ([In (z, w)] @ formulas_here [d, e] @ [nf_of (z, d), nf_of (z, e)]) (fn known =>
    by (closed_by not_free 2 [z, d, e] :: pair_set (z, To (d, e)) :: set_of (formula known (T (V d, V e))) :: sets_of [z] @ known) (nf_of (z, To (d, e))))
  val nf_bound = law ["k.z", "k.u"] ([In (z, w)] @ formulas_here [u]) (fn known => bound_not_free (formula known (A (z, V u)) :: known) (z, u))
  fun nf_shape known z c =
    let val goal = nf_of (z, term c)
    in case c of
         V _ => by known goal
       | B => use_law nf_bottom [z] known goal
       | T (c, d) => use_law nf_to [z, term c, term d] (formula known c :: formula known d :: nf_shape known z c :: nf_shape known z d :: known) goal
       | A (k, c) => if k = z then use_law nf_bound [z, term c] (formula known c :: known) goal
                     else use_law not_free_all [z, k, term c] (formula known c :: nf_shape known z c :: known) goal end
  val put_all = law ["k.z", "k", "i", "k.u", "k.u'"]
    ([In (z, w), In (k, w), In (i, w), differ (i, k), differ (i, z)] @ formulas_here [u, u'] @ [put (z, k) (u, u')]) (fn known =>
      let val (t, t') = (All (i, u), All (i, u'))
      in by (closed_by free_for_class 4 [z, k, i, u] :: closed_by substitution 4 [z, k, i, u, u'] :: set_of (formula known (A (i, V u))) ::
             set_of (formula known (A (i, V u'))) :: tuple_sets [z, k, t] @ tuple_sets [z, k, t, t'] @ sets_of [z, k] @ known) (put (z, k) (t, t')) end)
  (* leaf t: SOME t', if put (z, k) (t, t') is known *)
  fun put_shape known (z, k) leaf c =
    case c of
      V t => let val t' = leaf t in (V t', by known (put (z, k) (t, t'))) end
    | B => (B, use_law put_bottom [z, k] known (put (z, k) (Bottom, Bottom)))
    | T (c, d) =>
        let val ((c', one), (d', two)) = (put_shape known (z, k) leaf c, put_shape known (z, k) leaf d)
        in (T (c', d'), use_law put_to (z :: k :: List.map term [c, d, c', d']) (one :: two :: List.map (formula known) [c, d, c', d'] @ known)
              (put (z, k) (To (term c, term d), To (term c', term d')))) end
    | A (i, c) =>
        let val (c', one) = put_shape known (z, k) leaf c
        in (A (i, c'), use_law put_all [z, k, i, term c, term c'] (one :: formula known c :: formula known c' :: known)
              (put (z, k) (All (i, term c), All (i, term c')))) end
  (* (a in b) with z for k: the variables other than k stay *)
  val (a, b, a', b') = (v "k.a", v "k.b", v "k.a'", v "k.b'")
  fun becomes (s, t) = Or (And (Equal (s, k), Equal (t, z)), And (differ (s, k), Equal (t, s)))
  val put_in_member = law ["k.z", "k", "k.a", "k.b", "k.a'", "k.b'"]
    (List.map (fn t => In (t, w)) [z, k, a, b, a', b'] @ [becomes (a, a'), becomes (b, b')]) (fn known =>
      let val (t, t') = (Member (a, b), Member (a', b'))
      in by (closed_by free_for_class 1 [z, k, a, b] :: closed_by substitution 1 [z, k, a, b, a', b'] :: set_of (member_in known (a, b)) ::
             set_of (member_in known (a', b')) :: tuple_sets [z, k, t] @ tuple_sets [z, k, t, t'] @ sets_of [z, k] @ known) (put (z, k) (t, t')) end)
  fun member_put known (z, k) (a, b) =
    let fun value a = if a = k then z else a
        val (a', b') = (value a, value b)
    in use_law put_in_member [z, k, a, b, a', b'] (List.map Q.reflexive [z, k, a, b] @ known) (put (z, k) (Member (a, b), Member (a', b'))) end
  val nf_member = law ["k.z", "k.a", "k.b"] (List.map (fn t => In (t, w)) [z, a, b] @ [differ (a, z), differ (b, z)]) (fn known =>
    by (closed_by not_free 1 [z, a, b] :: pair_set (z, Member (a, b)) :: set_of (member_in known (a, b)) :: sets_of [z] @ known) (nf_of (z, Member (a, b))))

  (* two_ways l (s, t): (s -> t) and (t -> s) are provable from l *)
  val same_to = law ["l", "k.d", "k.e", "k.d'", "k.e'"] ([at_l] @ formulas_here [d, e, d', e'] @ [two_ways l (d, d'), two_ways l (e, e')]) (fn known =>
    let val rules = logic l known
        fun way (s, t) = by known (proves l (To (s, t)))
    in and_intro (#composed rules (V d, V e) (V d', V e') (way (d', d)) (way (e, e')))
                 (#composed rules (V d', V e') (V d, V e) (way (d, d')) (way (e', e))) end)
  val same_all = law ["l", "k", "k.d", "k.d'"] ([at_l, In (k, w)] @ formulas_here [d, d'] @ [free_in_none (f, oc, nf) (k, l), two_ways l (d, d')]) (fn known =>
    let fun way (s, t) = all_monotone (#closed sequents) l known k (V s, V t) (by known (proves l (To (s, t))))
    in and_intro (way (d, d')) (way (d', d)) end)
  val same_itself = law ["l", "k.d"] [at_l, In (d, f)] (fn known => let val th = #identity (logic l known) (V d) in and_intro th th end)
  val same_follow = law ["l", "k.d", "k.e", "k.u"] ([at_l] @ formulas_here [d, e, u] @ [two_ways l (d, e), two_ways l (e, u)]) (fn known =>
    let val rules = logic l known
        fun way (s, t) = by known (proves l (To (s, t)))
    in and_intro (#follow rules (V d, V e, V u) (way (d, e)) (way (e, u))) (#follow rules (V u, V e, V d) (way (u, e)) (way (e, d))) end)
  (* known: free_in_none for the bound variables of c *)
  fun same_shape known l (c, c') =
    let val goal = two_ways l (term c, term c')
    in if c = c' then use_law same_itself [l, term c] (formula known c :: known) goal else
       case (c, c') of
         (T (c, d), T (c', d')) =>
           use_law same_to (l :: List.map term [c, d, c', d']) (same_shape known l (c, c') :: same_shape known l (d, d') ::
             List.map (formula known) [c, d, c', d'] @ known) goal
       | (A (k, c), A (_, c')) =>
           use_law same_all [l, k, term c, term c'] (same_shape known l (c, c') :: formula known c :: formula known c' :: known) goal
       | _ => by known goal end

  (* ---- one more assumption u in front of l ---- *)
  val more_list = law ["l", "k.u"] [at_l, In (u, f)] (fn known => cons_in known (u, l))
  val here = law ["l", "k.u"] [at_l, In (u, f)] (fn known =>
    let val m = Cons (u, l)
        val known = cons_in known (u, l) :: known @ sets_of [u, m]
        val occ = by (closed_by occurs 0 [u, l] :: pair_set (u, m) :: known) (In (Ordered (u, m), oc))
    in by (closed_by sequents 6 [m, u] :: occ :: pair_set (m, u) :: known) (proves m u) end)
  val weaker = law ["l", "k.u", "k.d"] [at_l, In (u, f), In (d, f), proves l d] (fn known =>
    let
      val m = Cons (u, l)
      val known = cons_in known (u, l) :: known @ sets_of [l, u, d, m]
      val inner = [In (sx, f), In (Ordered (sx, l), oc)]
      val there = by (closed_by occurs 1 [sx, u, l] :: pair_set (sx, m) :: List.map assume inner @ sets_of [sx] @ known) (In (Ordered (sx, m), oc))
    in by (closed_by sequents 10 [l, m, d] :: generalisation "seq.x" (given inner there) :: pair_set (m, d) :: known) (proves m d) end)
  val without_it = law ["l", "k.u", "k.d"] [at_l, In (u, f), In (d, f), proves (Cons (u, l)) d] (fn known =>
    by (closed_by sequents 9 [l, u, d] :: pair_set (l, To (u, d)) :: set_of (formula known (T (V u, V d))) :: sets_of [l] @ known) (proves l (To (u, d))))
  val free_in_more = law ["l", "k", "k.u"] [at_l, In (u, f), nf_of (k, u), free_in_none (f, oc, nf) (k, l)] (fn known =>
    let
      val inner = [In (sx, f), In (Ordered (sx, Cons (u, l)), oc)]
      val either = by (values occurring_in_cons [sx, u, l] :: sets_of [sx, u, l] @ List.map assume inner @ known) (Or (Equal (sx, u), In (Ordered (sx, l), oc)))
      val e = Equal (sx, u)
      val one = discharge e (Q.replace [Q.symmetric (assume e)] (by known (nf_of (k, u))) (nf_of (k, sx)))
    in generalisation "seq.x" (given inner (by (either :: one :: values (by known (free_in_none (f, oc, nf) (k, l))) [sx] :: List.map assume inner) (nf_of (k, sx)))) end)
  val free_in_nil = law ["k"] [] (fn _ =>
    let val inner = [In (sx, f), In (Ordered (sx, Nil), oc)]
    in generalisation "seq.x" (given inner (by (values nothing_in_nil [sx] :: sets_of [sx] @ List.map assume inner) (nf_of (k, sx)))) end)
  val mp_law = law ["l", "k.d", "k.e"] [at_l, In (d, f), In (e, f), proves l d, proves l (To (d, e))] (fn known =>
    #mp (logic l known) (V d, V e) (by known (proves l d)) (by known (proves l (To (d, e)))))
  fun detach known l (c, d) = use_law mp_law [l, term c, term d] (formula known c :: formula known d :: known) (proves l (term d))

  (* ---- "and", "exists", "all" ---- *)
  val conj_parts = law ["l", "k.d", "k.e"] [at_l, In (d, f), In (e, f), proves l (Conj (d, e))] (fn known =>
    let val (one, two) = #halves (logic l known) (V d, V e) (List.last known) in and_intro one two end)
  val conj_join = law ["l", "k.d", "k.e"] [at_l, In (d, f), In (e, f), proves l d, proves l e] (fn known =>
    #both (logic l known) (V d, V e) (by known (proves l d)) (by known (proves l e)))
  val itself = law ["l", "k", "k.u"] [at_l, In (k, w), In (u, f), proves l (All (k, u))] (fn known =>
    use_law instance [l, k, k, u, u] (values itself_for_itself [u, k] :: known) (proves l u))
  val some_intro = law ["l", "k.z", "k", "k.u", "k.u'"]
    [at_l, In (z, w), In (k, w), In (u, f), In (u', f), put (z, k) (u, u'), proves l u'] (fn known =>
      let
        val none = A (k, negation (V u))
        val m = Cons (term none, l)
        val none_in = formula known none
        val more = use_law more_list [l, term none] (none_in :: known) (In (m, ls)) :: known
        val (_, put_no) = put_shape known (z, k) (fn _ => u') (negation (V u))
        val no = use_law instance [m, z, k, term (negation (V u)), term (negation (V u'))]
          (use_law here [l, term none] (none_in :: known) (proves m (term none)) :: put_no :: formula known (negation (V u)) :: formula known (negation (V u')) :: more)
          (proves m (term (negation (V u'))))
        val yes = use_law weaker [l, term none, u'] (none_in :: known) (proves m u')
        val falsum = #mp (logic m more) (V u', B) yes no
      in use_law without_it [l, term none, Bottom] (none_in :: bottom_in :: falsum :: known) (proves l (term (exists (k, V u)))) end)
  val some_elim = law ["l", "k", "k.u", "k.d"]
    [at_l, In (k, w), In (u, f), In (d, f), proves l (Some (k, u)), proves (Cons (u, l)) d, free_in_none (f, oc, nf) (k, l), nf_of (k, d)] (fn known =>
      let
        val not_d = negation (V d)
        val m = Cons (term not_d, l)
        val not_in = formula known not_d
        val more = use_law more_list [l, term not_d] (not_in :: known) (In (m, ls)) :: known
        val step = use_law without_it [l, u, d] known (proves l (To (u, d)))
        val step = use_law weaker [l, term not_d, To (u, d)] (step :: not_in :: formula known (T (V u, V d)) :: known) (proves m (To (u, d)))
        val not_here = use_law here [l, term not_d] (not_in :: known) (proves m (term not_d))
        val not_u = #follow (logic m more) (V u, V d, B) step not_here
        val free = use_law free_in_more [l, k, term not_d] (not_in :: nf_shape known k not_d :: known) (free_in_none (f, oc, nf) (k, m))
        val every = use_law general [m, k, term (negation (V u))] (not_u :: free :: formula known (negation (V u)) :: more) (proves m (All (k, term (negation (V u)))))
        val every_in = formula known (A (k, negation (V u)))
        val back = use_law without_it [l, term not_d, All (k, term (negation (V u)))] (every :: not_in :: every_in :: known)
          (proves l (To (term not_d, All (k, term (negation (V u))))))
        val rules = logic l known
      in #mp rules (negation not_d, V d) (#follow rules (not_d, A (k, negation (V u)), B) back (by known (proves l (Some (k, u))))) (#double_negation rules (V d)) end)

  (* if k is not free in u, then z is free for k in u, and u[z/k] is u *)
  val put_unchanged =
    let
      val z_in = assume (In (z, w))
      fun body ts = case ts of [i, u] => put (z, i) (u, u) | _ => raise Fail "put_unchanged"
      fun step premises c more known =
        let
          val known = z_in :: known
          val known = List.map (fn p => from_tuple body [i, p] known) premises @ known
          val known = more known @ known
          val known = set_of (formula known c) :: sets_of [i, z] @ known
          val t = term c
        in to_tuple body [i, t] known (by (tuple_sets [z, i, t] @ tuple_sets [z, i, t, t] @ known) (put (z, i) (t, t))) end
      fun turn (s, t) = discharge (Equal (s, t)) (Q.symmetric (assume (Equal (s, t))))
      val th = over_tuples [i, u] not_free body
        [step [] B (fn known => [by (closed_by free_for_class 0 [z, i] :: known) (statement (closed_by free_for_class 0 [z, i])),
                                 closed_by substitution 0 [z, i]]),
         step [] (V (Member (j, k))) (fn known => [member_in known (j, k), closed_by free_for_class 1 [z, i, j, k], Q.reflexive j, Q.reflexive k,
                                                   closed_by substitution 1 [z, i, j, k, j, k]]),
         step [p, q] (T (V p, V q)) (fn _ => [closed_by free_for_class 2 [z, i, p, q], closed_by substitution 2 [z, i, p, q, p, q]]),
         step [] (A (i, V p)) (fn known => [bound_not_free (formula known (A (i, V p)) :: known) (i, p), closed_by free_for_class 3 [z, i, i, p],
                                            closed_by substitution 3 [z, i, p]]),
         step [p] (A (j, V p)) (fn known =>
           let
             val whole = formula known (A (j, V p))
             val known = sets_of [i, j, z] @ known
             val e = Equal (i, j)
             val t = All (j, p)
             val same = discharge e (Q.replace [assume e] (by (closed_by substitution 3 [z, i, p] :: set_of (formula known (A (i, V p))) ::
                          tuple_sets [z, i, All (i, p), All (i, p)] @ known) (In (Quadruple (z, i, All (i, p), All (i, p)), su)))
                          (In (Quadruple (z, i, t, t), su)))
             val other = by (closed_by substitution 4 [z, i, j, p, p] :: turn (j, i) :: set_of whole :: tuple_sets [z, i, t, t] @ known)
                           (Implies (Not e, In (Quadruple (z, i, t, t), su)))
             val free = by (closed_by not_free 4 [i, j, p] :: pair_set (i, t) :: set_of whole :: known) (nf_of (i, t))
           in [by [same, other] (In (Quadruple (z, i, t, t), su)), free, closed_by free_for_class 3 [z, i, j, p]] end)]
      val hyps = [In (z, w), In (k, w), In (u, f), nf_of (k, u)]
    in close ["k.z", "k", "k.u"] (given hyps (from_tuple body [k, u] (use (List.last (List.map assume hyps)) (values th [Ordered (k, u)]) ::
         List.map assume hyps))) end

  val anywhere = law ["l", "k.d"] [at_l, In (d, f), proves Nil d] (fn known => from_nil known l (V d) (List.last known))
  (* ---- equality and "m is given by d": (all z ((z in m) iff d)) ---- *)
  val (n0, n1, n2) = (v "n0", v "n1", v "n2")
  val (m', c') = (v "k.m", v "k.n")
  fun same z (i, j) = A (z, both (member (z, i), member (z, j)))
  fun given_by z m c = A (z, both (member (z, m), c))
  fun all_formulas known cs = List.map (formula known) cs @ known
  val reflexive = law ["l", "k", "i"] [at_l, In (k, w), In (i, w)] (fn known =>
    let val known = member_in known (k, i) :: known
        val a = member (k, i)
        val both_in = formula known (both (a, a))
        val known = nil_list :: known
        val th = use_law same_itself [Nil, Member (k, i)] known (two_ways Nil (Member (k, i), Member (k, i)))
        val th = use_law join_both [Nil, Member (k, i), Member (k, i)] (th :: known) (proves Nil (term (both (a, a))))
        val th = use_law general [Nil, k, term (both (a, a))] (th :: both_in :: values free_in_nil [k] :: known) (proves Nil (Same k (i, i)))
    in use_law anywhere [l, Same k (i, i)] (th :: formula known (same k (i, i)) :: known) (proves l (Same k (i, i))) end)
  (* another bound variable *)
  val rebound = law ["l", "k.z", "k", "i", "j"] ([at_l] @ List.map (fn t => In (t, w)) [z, k, i, j] @
    [differ (z, i), differ (z, j), differ (k, i), differ (k, j), proves l (Same z (i, j))]) (fn known =>
      let
        val known = List.map (fn (a, b) => member_in known (a, b)) [(z, i), (z, j), (k, i), (k, j)] @ known
        val (s, t) = (Same z (i, j), Same k (i, j))
        val s_in = formula known (same z (i, j))
        val t_in = formula known (same k (i, j))
        val inside_in' = formula known (both (member (k, i), member (k, j)))
        val m = Cons (s, Nil)
        val known = use_law one_list [s] (s_in :: known) (And (In (m, ls), proves m s)) :: s_in :: known
        val at_k = values (use_law right_law [z, i, j, m] known (right m (i, j))) [k]
        val th = use_law join_both [m, Member (k, i), Member (k, j)] (at_k :: known) (proves m (inside k (i, j)))
        val free = use_law none_free [k, s] (values not_free_law [z, i, j, k] :: known) (free_in_none (f, oc, nf) (k, m))
        val th = use_law general [m, k, inside k (i, j)] (th :: free :: inside_in' :: known) (proves m t)
        val th = use_law discharged [l, s, t] (th :: t_in :: known) (proves l (To (s, t)))
      in use_law mp_law [l, s, t] (th :: t_in :: known) (proves l t) end)
  fun at_lists p = Forall ("l", Implies (at_l, p))
  fun all_lists known proof = generalisation "l" (discharge at_l (proof (assume at_l :: known)))
  val variables_in_w = List.map (fn t => In (t, w))
  val free_here = fn z => free_in_none (f, oc, nf) (z, l)
  (* what can be done with "m is given by d", and with (i = j): for each list l *)
  val given_elim = law ["k.z", "k.m", "k.d"] (variables_in_w [z, m'] @ [In (d, f)]) (fn known =>
    let val g = given_by z m' (V d)
    in generalisation "l" (given [at_l, proves l (term g)] (
         let val known = List.map assume [at_l, proves l (term g)] @ (member_in known (z, m') :: known)
             val c = both (member (z, m'), V d)
             val known = formula known c :: known
         in use_law split_both [l, Member (z, m'), d] (use_law itself [l, z, term c] known (proves l (term c)) :: known) (two_ways l (Member (z, m'), d)) end)) end)
  val given_intro = law ["k.z", "k.m", "k.d"] (variables_in_w [z, m'] @ [In (d, f)]) (fn known =>
    let val hyps = [at_l, free_here z, two_ways l (Member (z, m'), d)]
        val known = List.map assume hyps @ (member_in known (z, m') :: known)
        val c = both (member (z, m'), V d)
        val known = formula known c :: known
    in generalisation "l" (given hyps (use_law general [l, z, term c]
         (use_law join_both [l, Member (z, m'), d] known (proves l (term c)) :: known) (proves l (term (given_by z m' (V d)))))) end)
  val equal_here = [differ (z, m'), differ (z, c'), differ (n0, m'), differ (n0, c')]
  val same_elim = law ["k.z", "n0", "k.m", "k.n"] (variables_in_w [z, n0, m', c'] @ equal_here) (fn known =>
    let val hyps = [at_l, proves l (Same n0 (m', c'))]
        val known = List.map assume hyps @ known
    in generalisation "l" (given hyps (by (values (use_law right_law [n0, m', c', l] known (right l (m', c'))) [z] :: known)
         (two_ways l (Member (z, m'), Member (z, c'))))) end)
  val same_intro = law ["k.z", "n0", "k.m", "k.n"] (variables_in_w [z, n0, m', c'] @ equal_here) (fn known =>
    let val hyps = [at_l, free_here z, two_ways l (Member (z, m'), Member (z, c'))]
        val known = List.map assume hyps @ List.map (member_in known) [(z, m'), (z, c')] @ known
        val c = both (member (z, m'), member (z, c'))
        val known = formula known c :: known
        val th = use_law join_both [l, Member (z, m'), Member (z, c')] known (proves l (term c))
        val th = use_law general [l, z, term c] (th :: known) (proves l (Same z (m', c')))
    in generalisation "l" (given hyps (use_law rebound [l, z, n0, m', c'] (th :: known) (proves l (Same n0 (m', c'))))) end)
  (* if c is given by d, then (m = c) exactly if m is given by d. First for a formula u with the laws of (m = c), and formulas
     d', e' with the laws of "m is given by d" and "c is given by d" *)
  val given_same_law =
    let
      val (zm, zc) = (v "k.a", v "k.b")                    (* (z in m) and (z in c) *)
      fun elim (g, s, t) = Forall ("l", chain [at_l, proves l g] (two_ways l (s, t)))
      fun intro (g, s, t) = Forall ("l", chain [at_l, free_here z, two_ways l (s, t)] (proves l g))
      val laws = [elim (u, zm, zc), intro (u, zm, zc), elim (d', zm, d), intro (d', zm, d), elim (e', zc, d)]
    in law ["k.z", "k.a", "k.b", "k.u", "k.d'", "k.e'", "k.d"] ([In (z, w)] @ formulas_here [zm, zc, u, d', e', d] @
         [nf_of (z, u), nf_of (z, d'), nf_of (z, e')] @ laws) (fn known =>
      let
        val known = nil_list :: known
        val m = Cons (e', Nil)
        val known = use_law one_list [e'] known (And (In (m, ls), proves m e')) :: known
        val free_m = use_law none_free [z, e'] known (free_in_none (f, oc, nf) (z, m))
        fun at_list n known p = values (by known p) [n]
        fun with_more u =
          let val n = Cons (u, m)
          in (n, use_law more_list [m, u] known (In (n, ls)) :: use_law here [m, u] known (proves n u) :: use_law weaker [m, u, e'] known (proves n e') ::
                 use_law free_in_more [m, z, u] (free_m :: known) (free_in_none (f, oc, nf) (z, n)) :: known) end
        fun follow n known (a, b, c) one two = use_law same_follow [n, a, b, c] (one :: two :: known) (two_ways n (a, c))
        fun turn n (a, b) th = by [th] (two_ways n (b, a))
        val there =
          let val (n, known) = with_more u
              val zc_d = by (at_list n known (elim (e', zc, d)) :: known) (two_ways n (zc, d))
              val zm_zc = by (at_list n known (elim (u, zm, zc)) :: known) (two_ways n (zm, zc))
              val th = by (at_list n known (intro (d', zm, d)) :: follow n known (zm, zc, d) zm_zc zc_d :: known) (proves n d')
          in use_law without_it [m, u, d'] (th :: known) (proves m (To (u, d'))) end
        val back =
          let val (n, known) = with_more d'
              val zc_d = by (at_list n known (elim (e', zc, d)) :: known) (two_ways n (zc, d))
              val zm_d = by (at_list n known (elim (d', zm, d)) :: known) (two_ways n (zm, d))
              val th = by (at_list n known (intro (u, zm, zc)) :: follow n known (zm, d, zc) zm_d (turn n (zc, d) zc_d) :: known) (proves n u)
          in use_law without_it [m, d', u] (th :: known) (proves m (To (d', u))) end
      in and_intro there back end) end
  val given_same = law ["k.z", "n0", "k.m", "k.n", "k.d"] (variables_in_w [z, n0, m', c'] @ equal_here @ [In (d, f)]) (fn known =>
    let
      val known = List.map (member_in known) [(z, m'), (z, c'), (n0, m'), (n0, c')] @ known
      val (gm, gc, s) = (given_by z m' (V d), given_by z c' (V d), same n0 (m', c'))
      val laws = [values same_elim [z, n0, m', c'], values same_intro [z, n0, m', c'], values given_elim [z, m', d], values given_intro [z, m', d],
        values given_elim [z, c', d]]
      val free = [nf_shape known z gm, nf_shape known z gc, by (values not_free_law [n0, m', c', z] :: known) (nf_of (z, term s))]
    in use_law given_same_law [z, Member (z, m'), Member (z, c'), term s, term gm, term gc, d] (laws @ free @ all_formulas known [gm, gc, s])
         (two_ways (Cons (term gc, Nil)) (term s, term gm)) end)

  (* ---- "there is k with c" ---- *)
  (* the list with c in front of l, and what is known about it *)
  fun with_one known l c =
    let val c_in = formula known c
    in (Cons (term c, l), use_law more_list [l, term c] (c_in :: known) (In (Cons (term c, l), ls)) ::
          use_law here [l, term c] (c_in :: known) (proves (Cons (term c, l)) (term c)) :: c_in :: known) end
  fun moved known l c = use_law anywhere [l, term c] (formula known c :: known) (proves l (term c))      (* from Nil to l *)
  fun halves_of known l (c, d) = two (use_law conj_parts [l, term c, term d] (formula known c :: formula known d :: known) (And (proves l (term c), proves l (term d))))
  fun joined_with known l (c, d) = use_law conj_join [l, term c, term d] (formula known c :: formula known d :: known) (proves l (term (conj (c, d))))
  fun without known l (c, d) = use_law without_it [l, term c, term d] (formula known c :: formula known d :: known) (proves l (To (term c, term d)))
  val some_to = law ["l", "k", "k.u", "k.d"]
    [at_l, In (k, w), In (u, f), In (d, f), free_in_none (f, oc, nf) (k, l), nf_of (k, d), proves (Cons (u, l)) d] (fn known =>
      let
        val some = exists (k, V u)
        val step = without known l (V u, V d)
        val (m, more) = with_one known l some
        val (m', more') = with_one more m (V u)
        val step = use_law weaker [l, term some, To (u, d)] (step :: formula known (T (V u, V d)) :: more) (proves m (To (u, d)))
        val step = use_law weaker [m, u, To (u, d)] (step :: formula known (T (V u, V d)) :: more') (proves m' (To (u, d)))
        val inner = detach (step :: more') m' (V u, V d)
        val free = use_law free_in_more [l, k, term some] (nf_shape known k some :: more) (free_in_none (f, oc, nf) (k, m))
        val th = use_law some_elim [m, k, u, d] (inner :: free :: more) (proves m d)
      in without (th :: more) l (some, V d) end)
  (* if e is provable for z, and (e -> (d -> d')), then (exists k (e and d)) is d', where d' is d for z. For e: (k = z) *)
  val one_point = law ["k.z", "k", "k.e", "k.e'", "k.d", "k.d'"] ([In (z, w), In (k, w)] @ formulas_here [e, e', d, d'] @
    [nf_of (k, d'), put (z, k) (e, e'), put (z, k) (d, d'), proves Nil e', proves Nil (To (e, To (d, d')))]) (fn known =>
      let
        val known = nil_list :: known
        val (c, c') = (conj (V e, V d), conj (V e', V d'))
        val some = exists (k, c)
        val there =
          let val (m, more) = with_one known Nil c
              val (one, two) = halves_of more m (V e, V d)
              val step = detach (moved more m (T (V e, T (V d, V d'))) :: one :: more) m (V e, T (V d, V d'))
              val th = detach (step :: two :: more) m (V d, V d')
          in use_law some_to [Nil, k, term c, d'] (values free_in_nil [k] :: th :: more) (proves Nil (To (term some, d'))) end
        val back =
          let val (m, more) = with_one known Nil (V d')
              val both = joined_with (moved more m (V e') :: more) m (V e', V d')
              val (_, put_c) = put_shape more (z, k) (fn t => if t = e then e' else d') c
              val th = use_law some_intro [m, z, k, term c, term c'] (both :: put_c :: formula more c :: formula more c' :: more) (proves m (term some))
          in without (th :: more) Nil (V d', some) end
      in and_intro there back end)
  (* if there is a class k with u, and (u -> (d iff d')), then (exists k (u and d)) is d' *)
  val there_is_one = law ["k", "k.u", "k.d", "k.d'"] ([In (k, w)] @ formulas_here [u, d, d'] @
    [nf_of (k, d'), proves Nil (To (u, Both (d, d'))), proves Nil (Some (k, u))]) (fn known =>
      let
        val known = nil_list :: known
        val c = conj (V u, V d)
        val some = exists (k, c)
        (* u is provable from m: (d -> d') and (d' -> d) are, too *)
        fun ways known m =
          let val iff = both (V d, V d')
              val th = detach (moved known m (T (V u, iff)) :: known) m (V u, iff)
          in use_law split_both [m, d, d'] (th :: known) (two_ways m (d, d')) end
        val there =
          let val (m, more) = with_one known Nil c
              val (one, two) = halves_of more m (V u, V d)
              val th = detach (two :: and_left (ways (one :: more) m) :: more) m (V d, V d')
          in use_law some_to [Nil, k, term c, d'] (values free_in_nil [k] :: th :: more) (proves Nil (To (term some, d'))) end
        val back =
          let val (l, more) = with_one known Nil (V d')
              val (m, more') = with_one more l (V u)
              val b = use_law weaker [l, u, d'] more' (proves m d')
              val th = detach (b :: and_right (ways more' m) :: more') m (V d', V d)
              val th = joined_with (th :: more') m (V u, V d)
              val c_in = formula known c
              val same = values itself_for_itself [term c, k]
              val th = use_law some_intro [m, k, k, term c, term c] (th :: c_in :: same :: more') (proves m (term some))
              val free = use_law free_in_more [Nil, k, d'] (values free_in_nil [k] :: more) (free_in_none (f, oc, nf) (k, l))
              val th = use_law some_elim [l, k, u, term some] (th :: moved more l (exists (k, V u)) :: free :: nf_shape known k some :: formula known some :: more) (proves l (term some))
          in without (th :: more) Nil (V d', some) end
      in and_intro there back end)
end;
