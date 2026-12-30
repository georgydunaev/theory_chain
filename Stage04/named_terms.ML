(* theory_chain/Stage04/named_terms.ML: names for terms, and their first theorems. Load after equality.ML. Untrusted: each
   step is made by S.

   The names are functions that build a class term, like the abbreviations of Terms, and no symbols of the language. So no
   rule and no theorem is needed for them. The bound variables are new for the terms that are given. *)
structure Names =
struct
  local
    open Terms NewNames
    fun new_name ts = hd (new_names 1 ts)
    fun class ts p = let val x = new_name ts in Class (x, p (Variable x)) end
  in
    (* the same formula as that of the language, made faster *)
    fun Set t = let val y = new_name [t] in Exists (y, In (t, Variable y)) end
    val EmptyClass = class [] (fn _ => False)
    val AllSets = class [] (fn _ => Not False)                                          (* the class of all sets *)
    fun Pair (s, t) = class [s, t] (fn x => Or (Equal (x, s), Equal (x, t)))        (* {s, t} *)
    fun Single t = Pair (t, t)
    (* (s, t), the class {{s}, {s, t}}, as {x | (exists y ((y = s) and (exists z ((z = t) and (x is {y} or {y, z})))))}. So s and t
       occur only once: with {{s}, {s, t}} written out, s would occur three times, and nested pairs would be very large *)
    fun Ordered (s, t) =
      case new_names 3 [s, t] of
        [y, z, x] =>
          let val (u, v, w) = (Variable y, Variable z, Variable x)
          in Class (x, Exists (y, And (Equal (u, s), Exists (z, And (Equal (v, t), Or (Equal (w, Single u), Equal (w, Pair (u, v)))))))) end
      | _ => raise Fail "Ordered"
    fun Union (s, t) = class [s, t] (fn x => Or (In (x, s), In (x, t)))
    fun Intersection (s, t) = class [s, t] (fn x => And (In (x, s), In (x, t)))
    fun Difference (s, t) = class [s, t] (fn x => And (In (x, s), Not (In (x, t))))
    (* the only class y with p, if there is exactly one: {z | (exists y (p and (z in y)))} *)
    fun The (y, p) = class [Class (y, p)] (fn z => Exists (y, And (p, In (z, Variable y))))
    (* f(t): the only set y with ((t, y) in f). Without "set" there may be many: for all y that are not sets, (t, y) is (t, t) *)
    fun Value (f, t) =
      let val y = new_name [f, t] in The (y, And (Set (Variable y), In (Ordered (t, Variable y), f))) end
  end
end;

functor NamedTerms (structure Before : STAGE03 structure S : STAGE04 where type stage03 = Before.theorem
                    val definitions : Kernel.theorem list) :
sig
  (* (t, c), for a class term c = {x | p}: ((t in c) iff ((t is a set) and p[t/x])). If t is not free for x in p, the bound
     variables of p get new names first *)
  val member : Terms.term * Terms.term -> S.theorem
  val element_is_set : S.theorem -> S.theorem                               (* from (s in t): (s is a set) *)
  val not_in_empty : Terms.term -> S.theorem                                (* (not (t in the empty class)) *)
  val empty_is_set : S.theorem
  val pair_is_set : Terms.term * Terms.term -> S.theorem                    (* ((s is a set) -> ((t is a set) -> ({s, t} is a set))) *)
  val ordered_is_set : Terms.term * Terms.term -> S.theorem                 (* the same for (s, t) *)
  val ordered_is_pair : Terms.term * Terms.term -> S.theorem                (* ((s, t) = {{s}, {s, t}}) *)
  (* (c, y, p) from p[c/y] and (all y (p -> (y = c))): (The (y, p) = c), if y is not free in c. The
     premises may have other names for bound variables *)
  val the_only : Terms.term * Terms.variable * Terms.formula -> S.theorem -> S.theorem -> S.theorem
end =
struct
  structure Rules = TermRules (S)
  structure Q = TermEquality (structure Before = Before structure S = S val definitions = definitions)
  open Terms S Rules Names
  fun use a f = modus_ponens a f
  fun new xs ts = L.other_than (xs @ List.concat (List.map variables_of_term ts))
  fun implied p f = discharge p (f (assume p))

  fun member (t, c) =
    case c of
      Variable _ => raise Fail "member: not a class term"
    | Class (x, p) =>
        let
          (* the same class with other bound variables, if this is necessary *)
          val q = if free_for (t, x, p) then p else Q.with_new_names t p
          val {set, condition, back} = membership (t, x, q)
          val both = And (Set t, substitute (t, x, q))
          val law = and_intro (implied (In (t, Class (x, q))) (fn h => and_intro (use h set) (use h condition)))
                              (implied both (fn h => use (and_right h) (use (and_left h) back)))
        in if p = q then law else Q.replace [] law (Iff (In (t, c), both)) end

  fun element_is_set e = case statement e of
      In (s, t) =>
        let val y = new [] [s, t]
            val th = implied (In (s, t)) (exists_intro (t, y, In (s, Variable y)))
        in use e (discharge (In (s, t)) (Q.replace [] (use (assume (In (s, t))) th) (Set s))) end
    | _ => raise Fail "element_is_set: not a formula (s in t)"

  fun not_in_empty t = implied (In (t, EmptyClass)) (fn h => and_right (use h (and_left (member (t, EmptyClass)))))
  (* from r, which follows from (exists x p): c is that formula, and proof makes r from p *)
  fun take c proof = case statement c of
      Implies (Forall (_, Implies (p, False)), False) => exists_elim c (proof (assume p))
    | _ => raise Fail "take"
  (* s = t, from the proofs of (x in s) -> (x in t) and back for a new variable x *)
  fun same x (s, t) there back =
    Q.from_elements (generalisation x (and_intro (implied (In (Variable x, s)) there) (implied (In (Variable x, t)) back)))

  val empty_is_set =
    take (stage03 (Before.stage00 Kernel.empty_set)) (fn h =>
      let
        val e = case statement (and_left h) of
            Implies (Forall (_, Implies (In (e, _), _)), _) => e | _ => raise Fail "empty_is_set"
        val x = new [] [e]
        val v = Variable x
        val equal = same x (e, EmptyClass) (fn i => anything (In (v, EmptyClass)) (use i (Q.put v (and_right h))))
                                      (fn i => anything (In (v, e)) (use i (not_in_empty v)))
      in Q.replace [equal] (and_left h) (Set EmptyClass) end)

  fun pair_is_set (s, t) =
    let
      val x = new [] [s, t]
      val k = new [x] [s, t]
      val p = new [x, k] [s, t]
      val (v, w) = (Variable x, Variable p)
      fun elements r = Forall (k, Iff (In (Variable k, v), In (Variable k, r)))
      (* (v = r) iff (v and r have the same elements) *)
      fun law r = and_intro (implied (Equal (v, r)) (Q.elements k)) (implied (elements r) Q.from_elements)
      val found = Exists (p, And (Set w, Forall (x, Iff (In (v, w), Or (elements s, elements t)))))
      val (one, two) = (assume (Set s), assume (Set t))
      (* from (all a (all b ((a is a set) -> ((b is a set) -> ...)))), with other names for the bound variables *)
      val axiom = Q.put t (Q.put s (stage03 (Before.stage00 Kernel.pairing)))
      val at_s = case statement axiom of
          Implies (_, r) => use one (Q.replace [] axiom (Implies (Set s, r))) | _ => raise Fail "pair_is_set"
      val at_t = use two (Q.replace [] at_s (Implies (Set t, found)))
      val pair = Pair (s, t)
    in
      discharge (Set s) (discharge (Set t) (take at_t (fn h =>
        let
          val inside = Q.replace [law s, law t] (all_elim v (and_right h)) (Iff (In (v, w), Or (Equal (v, s), Equal (v, t))))
          val laws = member (v, pair)
          val equal = same x (w, pair)
            (fn i => use (and_intro (element_is_set i) (use i (and_left inside))) (and_right laws))
            (fn i => use (and_right (use i (and_left laws))) (and_right inside))
        in Q.replace [equal] (and_left h) (Set pair) end)))
    end
  (* first for variables: letters, because the programs choose the names v0, v1, ... for bound variables *)
  val ordered_law =
    let
      val (s, t, x, y, z) = (Variable "s", Variable "t", "x", "y", "z")
      val (ordered, pair) = (Ordered (s, t), Pair (Single s, Pair (s, t)))
      val (e, u, v) = (Variable x, Variable y, Variable z)
      fun either (u, v) = Or (Equal (e, Single u), Equal (e, Pair (u, v)))
      fun two u = And (Equal (v, t), either (u, v))
      fun one u = And (Equal (u, s), Exists (z, two u))
      val law = Q.replace [] (member (e, ordered)) (Iff (In (e, ordered), And (Set e, Exists (y, one u))))
      val law' = Q.replace [] (member (e, pair)) (Iff (In (e, pair), And (Set e, either (s, t))))
      val equal = same x (ordered, pair)
        (fn i => take (Q.replace [] (and_right (use i (and_left law))) (Exists (y, one u))) (fn h =>
           take (Q.replace [] (and_right h) (Exists (z, two u))) (fn h' =>
             use (and_intro (element_is_set i) (Q.replace [and_left h, and_left h'] (and_right h') (either (s, t)))) (and_right law'))))
        (fn i =>
           let val inner = exists_intro (t, z, two s) (and_intro (Q.reflexive t) (and_right (use i (and_left law'))))
           in use (and_intro (element_is_set i) (exists_intro (s, y, one u) (and_intro (Q.reflexive s) inner))) (and_right law) end)
    in generalisation "s" (generalisation "t" equal) end
  fun ordered_is_pair (s, t) = Q.replace [] (Q.put t (Q.put s ordered_law)) (Equal (Ordered (s, t), Pair (Single s, Pair (s, t))))
  fun ordered_is_set (s, t) =
    let
      val (one, two) = (assume (Set s), assume (Set t))
      fun pair (s, t) a b = use b (use a (pair_is_set (s, t)))
    in discharge (Set s) (discharge (Set t) (Q.replace [ordered_is_pair (s, t)]
      (pair (Single s, Pair (s, t)) (pair (s, s) one one) (pair (s, t) one two)) (Set (Ordered (s, t))))) end

  fun the_only (c, y, p) holds only =
    let
      val result = Equal (The (y, p), c)
      val p = if free_for (c, y, p) then p else Q.with_new_names c p
      val at_c = substitute (c, y, p)
      val every = Forall (y, Implies (p, Equal (Variable y, c)))
      val _ = if free_in_term y c then raise Fail "the_only: the variable is free in the term" else ()
      (* the premises may have other names for bound variables *)
      val (holds, only) = (Q.replace [] holds at_c, Q.replace [] only every)
      val x = new (y :: variables p) [c]
      val v = Variable x
      val body = And (p, In (v, Variable y))
      val the = The (y, p)
      val laws = member (v, the)
      val equal = same x (the, c)
        (fn i => Q.replace [] (take (Q.replace [] (and_right (use i (and_left laws))) (Exists (y, body))) (fn h =>
          Q.replace [use (and_left h) (all_elim (Variable y) (assume every))] (and_right h) (In (v, c)))) (In (v, c)))
        (fn i => use (and_intro (element_is_set i) (exists_intro (c, y, body) (and_intro (assume at_c) i))) (and_right laws))
    in Q.replace [] (use holds (use only (discharge every (discharge at_c equal)))) result end
end;
