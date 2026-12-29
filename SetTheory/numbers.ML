(* theory_chain/SetTheory/numbers.ML: natural numbers and recursion, proved in Stage04. Load after relations.ML and
   inductive.ML. Untrusted: each step is made by S.

   Zero is the empty class, and the number after n is {n}: this needs only the axiom of pairing. The number after n as "n
   and all its elements" would need the axiom of union, which Stage00 does not have. The class of all numbers is not proved
   to be a set: that needs the axiom of infinity. *)
structure NumberNames =
struct
  open Terms
  val zero = Names.EmptyClass
  (* {n} as {x | x = n}. So n occurs only once: with {n, n} written out, the term for a number would double with each step *)
  fun after n = let val x = L.other_than (variables_of_term n) in Class (x, Equal (Variable x, n)) end
  val number_clauses : Clauses.clause list =
    [{variables = [], side = Not False, premises = [], result = zero},
     {variables = ["n"], side = Not False, premises = [Variable "n"], result = after (Variable "n")}]
  val Numbers = Clauses.Least number_clauses
  (* the function f with f(zero) = a and f(after n) = g(f(n)) *)
  fun recursion_clauses (a, g) : Clauses.clause list =
    let
      (* the variables n and y of the second clause, with other names if a or g has them *)
      val used = variables_of_term a @ variables_of_term g
      fun name x others = if List.exists (fn z => z = x) used then L.other_than (others @ used) else x
      val x = name "n" ["y"]
      val x' = name "y" [x, "n"]
      val (n, y) = (Variable x, Variable x')
      val next = Names.Value (g, y)
    in [{variables = [], side = Not False, premises = [], result = Names.Ordered (zero, a)},
        {variables = [x, x'], side = And (Set n, And (Set y, Set next)), premises = [Names.Ordered (n, y)],
         result = Names.Ordered (after n, next)}] end
  fun Recursion (a, g) = Clauses.Least (recursion_clauses (a, g))
end;

functor Numbers (structure Before : STAGE03 structure S : STAGE04 where type stage03 = Before.theorem
                 val definitions : Kernel.theorem list) =
struct
  structure Tools = Tools (structure Before = Before structure S = S val definitions = definitions)
  structure X = Relations (structure Before = Before structure S = S val definitions = definitions)
  structure I = Inductive (structure Before = Before structure S = S val definitions = definitions)
  local
    open Terms S Tools.Rules Tools Names RelationNames NumberNames
    val [a, d, g, m, n, u, w, y, z] = List.map Variable ["a", "d", "g", "m", "n", "u", "w", "y", "z"]
    val {closed = closed_numbers, goals = number_goals, induction = number_induction, ...} = I.define number_clauses
    fun is_number t = In (t, Numbers)
    fun in_after (t, n) = Q.replace [] (N.member (t, after n)) (Iff (In (t, after n), And (Set t, Equal (t, n))))
    val single_law =                                       (* {n} = {n, n} *)
      let val x = Variable "x"
      in Q.from_elements (generalisation "x" (by [in_after (x, n), Q.reflexive x,
           Q.replace [] (N.member (x, Single n)) (Iff (In (x, Single n), And (Set x, Or (Equal (x, n), Equal (x, n)))))]
           (Iff (In (x, after n), In (x, Single n))))) end
    val single_is_set =                                    (* n: if n is a set, then {n} is a set *)
      let val h = Set (Single n)
      in close ["n"] (by [discharge h (Q.replace [single_law] (assume h) (Set (after n))), N.pair_is_set (n, n)] (Implies (Set n, Set (after n)))) end
    fun single_set t = all_elim t single_is_set
    val zero_set = N.empty_is_set
    (* n is a set: n is in {n} *)
    val own = by [in_after (n, n), Q.reflexive n] (Implies (Set n, In (n, after n)))
    val not_zero =                                         (* n: if n is a set, then not ({n} = zero) *)
      let val e = Equal (after n, zero)
      in close ["n"] (by [own, discharge e (Q.equivalent [assume e] (In (n, after n), In (n, zero))), N.not_in_empty n]
           (Implies (Set n, Not e))) end
    val injective =                                        (* n, m: for sets, ({n} = {m}) gives (n = m) *)
      let val e = Equal (after n, after m)
      in close ["n", "m"] (by [own, discharge e (Q.equivalent [assume e] (In (n, after n), In (n, after m))), in_after (n, m)]
           (chain [Set n, e] (Equal (n, m)))) end
  in
    val zero_is_number = by [List.nth (closed_numbers, 0), zero_set] (is_number zero)
    (* n: if n is a number, then after n is a number *)
    val after_is_number = close ["n"] (discharge (is_number n) (by [all_elim n (List.nth (closed_numbers, 1)), single_set n,
      N.element_is_set (assume (is_number n)), assume (is_number n)] (is_number (after n))))
    (* n: if n is a number, then not (after n = zero) *)
    val after_is_not_zero = close ["n"] (discharge (is_number n) (by [all_elim n not_zero, N.element_is_set (assume (is_number n))]
      (Not (Equal (after n, zero)))))
    (* n, m: for numbers, (after n = after m) gives (n = m) *)
    val after_injective = close ["n", "m"] (discharge (is_number n) (by [all_elim m (all_elim n injective), N.element_is_set (assume (is_number n))]
      (chain [is_number m, Equal (after n, after m)] (Equal (n, m)))))
    (* (x, p) first step: (all x (x is a number -> p)), from p[zero/x] and (all n (n is a number -> (p[n/x] -> p[after n/x]))).
       n is not free in p *)
    fun induction (x, p) first step =
      case number_goals (x, p) of
        [goal0, goal1] =>
          let
            val step0 = by [Q.replace [] first (put_in (zero, x, p))] goal0
            val step1 = close ["n"] (by [at [n] step (chain [is_number n, put_in (n, x, p)] (put_in (after n, x, p)))]
              (case goal1 of Forall (_, q) => q | _ => goal1))
          in number_induction (x, p) [step0, step1] end
      | _ => raise Fail "induction"

    (* ---- recursion ---- *)
    local
      val f = Recursion (a, g)
      val {closed, goals, induction = f_induction, cases, ...} = I.define (recursion_clauses (a, g))
      val all_cases = cases ()
      fun next y = Value (g, y)
      val start = In (a, d)
      val stays = Forall ("y", Implies (In (y, d), In (next y, d)))
      val known = [assume start, assume stays]
      val a_set = N.element_is_set (assume start)
      fun stays_at y = at [y] (assume stays) (Implies (In (y, d), In (next y, d)))
      (* from (y in d): g(y) is a set *)
      fun next_set y = discharge (In (y, d)) (N.element_is_set (use (assume (In (y, d))) (stays_at y)))
      fun member_set (s, t) = discharge (In (s, t)) (N.element_is_set (assume (In (s, t))))
      fun pair (s, t) = In (Ordered (s, t), f)
      fun ordered_set (s, t) = N.ordered_is_set (s, t)
      val f_zero = by [List.nth (closed, 0), ordered_set (zero, a), zero_set, a_set] (pair (zero, a))
      fun f_after (n, y) = by [at [n, y] (List.nth (closed, 1)) (chain [And (Set n, And (Set y, Set (next y))), pair (n, y),
            Set (Ordered (after n, next y))] (pair (after n, next y))),
          ordered_set (after n, next y), single_set n, next_set y, member_set (y, d)]
        (chain [Set n, In (y, d), pair (n, y)] (pair (after n, next y)))
      (* f has only pairs of a number and an element of d *)
      val box = Product (Numbers, d)
      fun in_box (s, t) = at [Numbers, d, s, t] X.in_product
        (chain [Set s, Set t] (Iff (In (Ordered (s, t), box), And (is_number s, In (t, d)))))
      val inside_box =
        let
          val p = In (Variable "q", box)
          val step0 = by ([in_box (zero, a), zero_is_number, zero_set, a_set] @ known) (List.nth (goals ("q", p), 0))
          val step1 = close ["n", "y"] (by [in_box (n, y), in_box (after n, next y), all_elim n after_is_number, stays_at y, next_set y, single_set n]
            (case List.nth (goals ("q", p), 1) of Forall (_, Forall (_, q)) => q | q => q))
        in f_induction ("q", p) [step0, step1] end
      fun parts (s, t) = by [at [Ordered (s, t)] inside_box (Implies (pair (s, t), In (Ordered (s, t), box))), in_box (s, t)]
        (chain [Set s, Set t, pair (s, t)] (And (is_number s, In (t, d))))

      (* the last clause that was used for (s, t) *)
      fun last (s, t) =
        let
          val r = Ordered (s, t)
          val first = And (Not False, And (Set (Ordered (zero, a)), Equal (r, Ordered (zero, a))))
          val second = And (And (Set m, And (Set u, Set (next u))), And (pair (m, u),
            And (Set (Ordered (after m, next u)), Equal (r, Ordered (after m, next u)))))
        in at [r] all_cases (Implies (pair (s, t), Or (first, Exists ("m", Exists ("u", second))))) end
      fun equal_parts (s, t) (s', t') = at [s, t, s', t'] X.ordered_equal
        (chain [Set s, Set t, Set s', Set t', Equal (Ordered (s, t), Ordered (s', t'))] (And (Equal (s, s'), Equal (t, t'))))
      fun cases_of th = case statement th of
          Implies (_, Implies (Implies (first, _), second)) => (first, second) | _ => raise Fail "cases_of"
      fun from_second second proof = discharge second (take "m" (assume second) (fn h => take "u" h proof))
      (* y is a set and ((zero, y) in f): (y = a) *)
      fun at_zero y =
        let
          val cases = last (zero, y)
          val (_, second) = cases_of cases
          val goal = Equal (y, a)
          val premises = [Set y, pair (zero, y)]
          val sets = [zero_set, a_set, assume (Set y)]
          val other = from_second second (fn h =>
            by (h :: equal_parts (zero, y) (after m, next u) :: single_set m :: all_elim m not_zero ::
                discharge (Equal (zero, after m)) (Q.symmetric (assume (Equal (zero, after m)))) :: sets) goal)
        in given premises (by (cases :: other :: equal_parts (zero, y) (zero, a) :: assume (pair (zero, y)) :: sets) goal) end
      (* n and y are sets and ((after n, y) in f): there is a set u with ((n, u) in f) and (y = g(u)) *)
      fun before_after y =
        let
          val cases = last (after n, y)
          val (_, second) = cases_of cases
          fun here u = And (Set u, And (pair (n, u), Equal (y, next u)))
          val goal = Exists ("u", here u)
          val premises = [Set n, Set y, pair (after n, y)]
          val sets = List.map assume [Set n, Set y]
          val other = from_second second (fn h =>
            let
              val equal = by (h :: equal_parts (after n, y) (after m, next u) :: single_set m :: single_set n ::
                              all_elim m (all_elim n injective) :: sets) (And (Equal (n, m), Equal (y, next u)))
              val moved = Q.replace [and_left equal] (by [h] (pair (m, u))) (pair (n, u))
            in witness (u, "u", here u) (by [h, moved, equal] (here u)) end)
        in given premises (by (cases :: other :: equal_parts (after n, y) (zero, a) :: single_set n :: all_elim n not_zero ::
             zero_set :: a_set :: assume (pair (after n, y)) :: sets) goal) end

      (* there is only one value *)
      fun one n = every ["y", "z"] (chain [Set y, Set z, pair (n, y), pair (n, z)] (Equal (y, z)))
      val only_one =
        let
          val first =
            let val premises = [Set y, Set z, pair (zero, y), pair (zero, z)]
                val hyps = List.map assume premises
            in close ["y", "z"] (given premises (Q.transitive (by (at_zero y :: hyps) (Equal (y, a))) (Q.symmetric (by (at_zero z :: hyps) (Equal (z, a)))))) end
          val step =
            let
              val premises = [Set y, Set z, pair (after n, y), pair (after n, z)]
              val outer = [is_number n, one n]
              val hyps = member_set (n, Numbers) :: List.map assume (outer @ premises)
              fun some y = by (before_after y :: hyps) (case statement (before_after y) of
                  Implies (_, Implies (_, Implies (_, q))) => q | q => q)
              val th = take "u" (some y) (fn h => take "w" (some z) (fn k =>
                let val equal = by (h :: k :: at [u, w] (assume (one n)) (chain [Set u, Set w, pair (n, u), pair (n, w)] (Equal (u, w))) :: hyps) (Equal (u, w))
                in Q.replace [Q.symmetric (by [h] (Equal (y, next u))), Q.symmetric (by [k] (Equal (z, next w)))]
                     (Q.equal [equal] (next u, next w)) (Equal (y, z)) end))
            in close ["n"] (given outer (close ["y", "z"] (given premises th))) end
        in induction ("m", one m) first step end
      val function =
        let
          val premises = [Set w, Set y, Set z, pair (w, y), pair (w, z)]
          val hyps = List.map assume premises
          val number = by (parts (w, y) :: hyps) (is_number w)
          val only = at [y, z] (use number (at [w] only_one (Implies (is_number w, one w)))) (chain [Set y, Set z, pair (w, y), pair (w, z)] (Equal (y, z)))
        in Q.replace [] (close ["w", "y", "z"] (given premises (by (only :: hyps) (Equal (y, z))))) (Function f) end
      val relation =
        let
          val q = Variable "q"
          val pairs = Exists ("y", Exists ("z", is_pair q (y, z) (Not False)))
          val all = X.pairs_relation [Numbers, d] (fn (x, y) => And (is_number x, In (y, d)))
        in Q.replace [] (generalisation "q" (by [at [q] all (Implies (In (q, box), pairs)), all_elim q inside_box] (Implies (In (q, f), pairs)))) (Relation f) end
      (* each number has a value in d *)
      fun has n = Exists ("y", And (In (y, d), pair (n, y)))
      val has_value =
        let
          val first = witness (a, "y", And (In (y, d), pair (zero, y))) (by (f_zero :: known) (And (start, pair (zero, a))))
          val step = close ["n"] (given [is_number n, has n] (take "y" (assume (has n)) (fn h =>
            witness (next y, "y", And (In (y, d), pair (after n, y)))
              (by [h, f_after (n, y), stays_at y, use (assume (is_number n)) (member_set (n, Numbers))] (And (In (next y, d), pair (after n, next y)))))))
        in induction ("m", has m) first step end
      val in_domain = Q.replace [] (N.member (w, Domain f)) (Iff (In (w, Domain f), And (Set w, Exists ("y", And (Set y, pair (w, y))))))
      fun value_is (s, t) = at [f, s, t] X.value (chain [Function f, Set s, Set t, pair (s, t)] (Equal (Value (f, s), t)))
      (* w is a number: w is in the domain, and f(w) is in d *)
      val values =
        let val h = assume (is_number w)
            val w_set = N.element_is_set h
        in discharge (is_number w) (take "y" (use h (at [w] has_value (Implies (is_number w, has w)))) (fn k =>
             let
               val y_set = by [k, member_set (y, d)] (Set y)
               val equal = by [k, value_is (w, y), function, w_set, y_set] (Equal (Value (f, w), y))
               val inside = witness (y, "y", And (Set y, pair (w, y))) (by [k, y_set] (And (Set y, pair (w, y))))
             in by [in_domain, inside, w_set, Q.replace [equal] (by [k] (In (y, d))) (In (Value (f, w), d))]
                  (And (In (w, Domain f), In (Value (f, w), d))) end)) end
      val domain =
        let
          val back = discharge (In (w, Domain f)) (take "y" (by [in_domain, assume (In (w, Domain f))] (Exists ("y", And (Set y, pair (w, y))))) (fn k =>
            by [k, parts (w, y), in_domain, assume (In (w, Domain f))] (is_number w)))
        in Q.from_elements (generalisation "w" (by [back, values] (Iff (In (w, Domain f), is_number w)))) end
      val value_zero = by [value_is (zero, a), function, zero_set, a_set, f_zero] (Equal (Value (f, zero), a))
      val value_after =
        let
          val h = assume (is_number n)
          val v = Value (f, n)
          val at_n = at [n] (generalisation "w" values) (Implies (is_number n, And (In (n, Domain f), In (v, d))))
          val holds = at [f, n] X.at_value (chain [Function f, In (n, Domain f)] (And (Set v, pair (n, v))))
          val n_set = N.element_is_set h
        in close ["n"] (discharge (is_number n) (by [h, at_n, holds, function, n_set, single_set n, f_after (n, v), next_set v, value_is (after n, next v)]
             (Equal (Value (f, after n), next v)))) end
      val into = close ["n"] (by [at [n] (generalisation "w" values) (Implies (is_number n, And (In (n, Domain f), In (Value (f, n), d))))]
        (Implies (is_number n, In (Value (f, n), d))))
      fun both th th' = and_intro th th'
    in
      (* a, g, d: if (a in d) and g(y) is in d for each y in d, then f = Recursion (a, g) is a relation and a function, its
         domain is the class of all numbers, f(zero) = a, f(after n) = g(f(n)) for each number n, and f(n) is in d *)
      val recursion = close ["a", "g", "d"] (given [start, stays]
        (both relation (both function (both domain (both value_zero (both value_after into))))))
    end
  end
end;
