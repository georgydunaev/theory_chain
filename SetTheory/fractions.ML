(* theory_chain/SetTheory/fractions.ML: the order of the fractions a/b, and the real numbers as cuts of fractions, proved in
   Stage04. Load after order.ML and cuts.ML. Untrusted: each step is made by S.

   A fraction is a pair (a, b) of natural numbers, b is not 0. (a, b) is at most (c, d) if a * d is at most c * b. So (1, 2) and
   (2, 4) are different pairs with the same value: each is at most the other. As in order.ML, the laws are proved for variables p
   and q in place of addition and multiplication. *)
structure FractionNames =
struct
  local
    open Terms Names RelationNames NumberNames ArithmeticNames OrderNames CutNames Symbols
    val [a, b, c, d, p, q] = List.map Variable ["frac.a", "frac.b", "frac.c", "frac.d", "frac.p", "frac.q"]
    fun at_most p q ((a, b), (c, d)) = AtMost p (At q (a, d), At q (c, b))
    val order = symbol "fraction_order" ["frac.p", "frac.q"] (Pairs [p, q] (fn (x, y) =>
      numbers ["frac.a", "frac.b", "frac.c", "frac.d"] (Implies (Equal (x, Ordered (a, b)), Implies (Equal (y, Ordered (c, d)),
        at_most p q ((a, b), (c, d)))))))
  in
    fun is_fraction (a, b) = And (number a, And (number b, Not (Equal (b, zero))))
    val Fractions = symbol "fractions" [] (Pairs [] is_fraction) []
    fun component_order p q = at_most p q
    fun FractionOrder (p, q) = order [p, q]                                    (* the pairs (x, y) of fractions: x is at most y *)
    val ByValue = FractionOrder (Plus, Times)
    (* a is a real number that is not negative: the class of the fractions that are less than it. 0 is the empty class *)
    val Real = Cut (Fractions, ByValue)
    fun order_of_fractions r = [compared (Fractions, r), transitive (Fractions, r), dense (Fractions, r)]
    (* the theorems about real numbers, for all a, b, h, k, x, y: cut_laws, without the premises about the order *)
    val real_names = List.drop (names, 2)
    val real_laws =
      let
        fun put p = substitute (Fractions, "f", substitute (ByValue, "r", p))
        val premises = order_of_fractions ByValue
        fun without (Implies (h, p)) = if List.exists (fn h' => h = h') premises then without p else Implies (h, p)
          | without p = p
      in List.map (without o put) cut_laws end
  end
end;

functor FractionLaws (structure Before : STAGE03 structure S : STAGE04 where type stage03 = Before.theorem
                      val definitions : Kernel.theorem list) :
sig
  val fractions_ordered : S.theorem list                   (* order_of_fractions ByValue *)
  val reals : S.theorem list                               (* every real_names p for each p of real_laws *)
end =
struct
  structure X = Relations (structure Before = Before structure S = S val definitions = definitions)
  structure A = Arithmetic (structure Before = Before structure S = S val definitions = definitions)
  structure O = Order (structure Before = Before structure S = S val definitions = definitions)
  structure C = Cuts (structure Before = Before structure S = S val definitions = definitions)
  open Terms S X.Tools.Rules X.Tools Names RelationNames NumberNames ArithmeticNames OrderNames CutNames FractionNames
  val [a, b, c, d, e, g, m, n, p, q, r, s, t, x, y, z] =
    List.map Variable ["a", "b", "c", "d", "e", "g", "m", "n", "p", "q", "r", "s", "t", "x", "y", "z"]
  val (law, follow, turned) = (A.law, A.follow, Q.symmetric)
  fun is f th = Q.replace [] th f
  (* as use, but a may have other names for bound variables than the premise of th *)
  fun use a th = case statement th of
      Implies (h, _) => modus_ponens (if statement a = h then a else is h a) th | _ => raise Fail "use"
  fun from f proof = discharge f (proof (assume f))
  fun for_numbers xs th = List.foldr (fn (x, th) => generalisation x (discharge (number (Variable x)) th)) th xs
  val zero_in = A.zero_is_number
  val set = N.element_is_set
  fun nonzero t = Not (Equal (t, zero))

  (* ---- numbers, for p and q ---- *)
  val laws = [additions p, plus_laws p, multiplications p q, times_laws p q, cancel_laws p q, order_laws p q]
  val [[p0, _, pn], [zero_plus, plus_commute, plus_associate], [_, _, qn], [times_commute, distribute, times_associate],
       [cancel, cancel_factor], [zero_least, reflexive, through, antisymmetric, total, plus_monotone, times_monotone]] =
    List.map (List.map (fn f => law (assume f))) laws
  fun plus (s, t) = At p (s, t)
  fun times (s, t) = At q (s, t)
  fun le (s, t) = AtMost p (s, t)
  val [at_a, at_b, at_c, at_d, at_e, at_g, at_m, at_n, at_y] = List.map (assume o number) [a, b, c, d, e, g, m, n, y]
  fun equal es (s, t) = Q.equal es (s, t)
  (* (r * s) * t = (r * t) * s *)
  fun exchange known (r, s, t) =
    follow [times_associate known [r, s, t], equal [times_commute known [s, t]] (times (r, times (s, t)), times (r, times (t, s))),
      turned (times_associate known [r, t, s])]
  (* (r + s) * t = r * t + s * t *)
  fun distribute_right known (r, s, t) =
    follow [times_commute (pn known [r, s] :: known) [plus (r, s), t], distribute known [t, r, s],
      equal [times_commute known [t, r], times_commute known [t, s]] (plus (times (t, r), times (t, s)), plus (times (r, t), times (s, t)))]
  (* if n is not 0 and m * n is at most y * n, then m is at most y *)
  val factor_away = for_numbers ["m", "y", "n"] (given [nonzero n, le (times (m, n), times (y, n))]
    let
      val known = [at_m, at_y, at_n]
      val back = from (le (y, m)) (fn a => use a (times_monotone known [y, m, n]))
      val (mn, yn) = (qn known [m, n], qn known [y, n])
      val same = from (Equal (m, y)) (fn e => is (le (m, y)) (Q.replace [e] (reflexive known [m]) (le (m, y))))
    in by [assume (nonzero n), assume (le (times (m, n), times (y, n))), total known [m, y], back,
           antisymmetric [mn, yn] [times (m, n), times (y, n)], cancel_factor known [m, y, n], same] (le (m, y)) end)
  (* if m + n is at most y + n, then m is at most y *)
  val summand_away = for_numbers ["m", "y", "n"] (from (le (plus (m, n), plus (y, n))) (fn less =>
    let
      val known = [at_m, at_y, at_n]
      val back = from (le (y, m)) (fn a => use a (plus_monotone known [y, m, n]))
      val (mn, yn) = (pn known [m, n], pn known [y, n])
      val same = from (Equal (m, y)) (fn e => Q.replace [e] (reflexive known [m]) (le (m, y)))
    in by [less, total known [m, y], back, antisymmetric [mn, yn] [plus (m, n), plus (y, n)], cancel known [m, y, n], same] (le (m, y)) end))
  (* if n is not 0, then m + n is not 0 *)
  val sum_not_zero = for_numbers ["m", "n"] (from (nonzero n) (fn no =>
    let
      val known = [at_m, at_n, zero_in]
      val sum = Equal (plus (m, n), zero)
      val less = from sum (fn e => Q.replace [zero_plus known [n], e] (use (zero_least known [m]) (plus_monotone known [zero, m, n])) (le (n, zero)))
          val none = is (Implies (le (n, zero), Equal (n, zero))) (from (le (n, zero)) (fn a =>
        use (zero_least known [n]) (use a (antisymmetric known [n, zero]))))
    in by [no, less, none] (Not sum) end))

  (* ---- the order of fractions, by their parts ---- *)
  val order = FractionOrder (p, q)
  val parts = component_order p q
  val values_less = numbers ["a", "b", "c", "d"] (Implies (Equal (x, Ordered (a, b)), Implies (Equal (y, Ordered (c, d)), parts ((a, b), (c, d)))))
  (* for sets x, y: (((x, y) in the order) iff values_less) *)
  val in_order = X.in_pairs [p, q] (fn (x, y) =>
    let val names = ["frac.a", "frac.b", "frac.c", "frac.d"]
        val [a, b, c, d] = List.map Variable names
    in numbers names (Implies (Equal (x, Ordered (a, b)), Implies (Equal (y, Ordered (c, d)), parts ((a, b), (c, d))))) end)
  val in_order = is (every ["x", "y"] (chain [Set x, Set y] (Iff (In (Ordered (x, y), order), values_less)))) in_order
  fun pair_set (s_in, t_in) (s, t) = by [N.ordered_is_set (s, t), set s_in, set t_in] (Set (Ordered (s, t)))
  (* for numbers a, b, c, d: ((((a, b), (c, d)) in the order) iff (a * d is at most c * b)) *)
  val by_parts =
    let
      val (one, two) = (Ordered (a, b), Ordered (c, d))
      val at_pairs = at [one, two] in_order (chain [Set one, Set two] (Iff (In (Ordered (one, two), order),
        substitute (one, "x", substitute (two, "y", Q.with_new_names (Ordered (one, two)) values_less)))))
      val law_here = use (pair_set (at_c, at_d) (c, d)) (use (pair_set (at_a, at_b) (a, b)) at_pairs)
      val [a', b', c', d'] = List.map Variable ["a'", "b'", "c'", "d'"]
      val shape = numbers ["a'", "b'", "c'", "d'"] (Implies (Equal (one, Ordered (a', b')), Implies (Equal (two, Ordered (c', d')), parts ((a', b'), (c', d')))))
      val law_here = is (Iff (In (Ordered (one, two), order), shape)) law_here
      val there = from shape (fn h =>
        use (Q.reflexive two) (use (Q.reflexive one) (law h [at_a, at_b, at_c, at_d] [a, b, c, d])))
      val back = from (parts ((a, b), (c, d))) (fn less => is shape (for_numbers ["a'", "b'", "c'", "d'"]
        (from (Equal (one, Ordered (a', b'))) (fn e => from (Equal (two, Ordered (c', d'))) (fn e' =>
          let
            fun same (s, t, s', t') ins e =
              let val both = And (Equal (s, s'), Equal (t, t'))
                  val th = by (e :: at [s, t, s', t'] X.ordered_equal (chain [Set s, Set t, Set s', Set t', Equal (Ordered (s, t), Ordered (s', t'))] both)
                                 :: List.map set ins) both
              in [and_left th, and_right th] end
            val equals = same (a, b, a', b') [at_a, at_b, assume (number a'), assume (number b')] e @
                         same (c, d, c', d') [at_c, at_d, assume (number c'), assume (number d')] e'
          in Q.replace equals less (parts ((a', b'), (c', d'))) end)))))
    in for_numbers ["a", "b", "c", "d"] (by [law_here, there, back] (Iff (In (Ordered (one, two), order), parts ((a, b), (c, d))))) end
  fun parts_law known (a, b) (c, d) =
    is (Iff (In (Ordered (Ordered (a, b), Ordered (c, d)), order), parts ((a, b), (c, d)))) (law by_parts known [a, b, c, d])

  (* a proof of p from (x is a fraction): proof gets the theorems for (a is a number), (b is a number), (b is not 0), and p for (a, b).
     goal: p as a function of x *)
  val is_pair_law = is (Iff (In (x, Fractions), And (Set x, Exists ("a", Exists ("b", is_pair x (a, b) (is_fraction (a, b)))))))
    (N.member (x, Fractions))
  fun with_parts (t, t_in) (a, b) goal proof =
    let
      val some = Exists (a, Exists (b, is_pair t (Variable a, Variable b) (is_fraction (Variable a, Variable b))))
      val pair = Ordered (Variable a, Variable b)
      val there = by [t_in, is (Iff (In (t, Fractions), And (Set t, some))) (all_elim t (generalisation "x" is_pair_law))] some
    in take a there (fn h => take b h (fn h =>
         let fun part f = by [h] f
             val e = part (Equal (t, pair))
         in Q.replace [turned e] (proof [part (number (Variable a)), part (number (Variable b)), part (nonzero (Variable b))]) goal end)) end
  (* (a, b) is a fraction *)
  fun pair_in (a_in, b_in, no) (a, b) =
    let
      val pair = Ordered (a, b)
      fun body (s, t) = is_pair pair (s, t) (is_fraction (s, t))
      val [s, t] = List.map Variable ["s", "t"]
      val th = witness (a, "s", Exists ("t", body (s, t))) (witness (b, "t", body (a, t))
        (by [a_in, b_in, no, set a_in, set b_in, Q.reflexive pair] (body (a, b))))
    in by [pair_set (a_in, b_in) (a, b), th, is (Iff (In (pair, Fractions), And (Set pair, Exists ("s", Exists ("t", body (s, t))))))
         (N.member (pair, Fractions))] (In (pair, Fractions)) end

  fun below (s, t) = CutNames.le order (s, t)
  (* (all x (x in Fractions -> p)) and so on, from proofs with parts *)
  fun for_fractions xs p proof =
    List.foldr (fn (x, th) => generalisation x (discharge (In (Variable x, Fractions)) th)) (proof (List.map (fn x => assume (In (Variable x, Fractions))) xs) p) xs
  val compared_here = is (compared (Fractions, order)) (for_fractions ["x", "y"] (Or (below (x, y), below (y, x))) (fn [x_in, y_in] => fn goal =>
    with_parts (x, x_in) ("a", "b") goal (fn [a_in, b_in, _] => with_parts (y, y_in) ("c", "d") (substitute (Ordered (a, b), "x", goal)) (fn [c_in, d_in, _] =>
      let val known = [a_in, b_in, c_in, d_in]
          val (one, two) = (Ordered (a, b), Ordered (c, d))
      in by [parts_law known (a, b) (c, d), parts_law known (c, d) (a, b), total [qn known [a, d], qn known [c, b]] [times (a, d), times (c, b)]]
           (Or (below (one, two), below (two, one))) end))))
  val transitive_here = is (transitive (Fractions, order)) (for_fractions ["x", "y", "z"]
    (Implies (below (x, y), Implies (below (y, z), below (x, z)))) (fn [x_in, y_in, z_in] => fn goal =>
    with_parts (x, x_in) ("a", "b") goal (fn [a_in, b_in, _] =>
    with_parts (y, y_in) ("c", "d") (substitute (Ordered (a, b), "x", goal)) (fn [c_in, d_in, d_not] =>
    with_parts (z, z_in) ("e", "g") (substitute (Ordered (c, d), "y", substitute (Ordered (a, b), "x", goal))) (fn [e_in, g_in, _] =>
      let
        val known = [a_in, b_in, c_in, d_in, e_in, g_in]
        val (one, two, three) = (Ordered (a, b), Ordered (c, d), Ordered (e, g))
        val (first, second) = (assume (below (one, two)), assume (below (two, three)))
        val first = by [first, parts_law known (a, b) (c, d)] (le (times (a, d), times (c, b)))
        val second = by [second, parts_law known (c, d) (e, g)] (le (times (c, g), times (e, d)))
        val ins = List.map (qn known) [[a, d], [c, b], [c, g], [e, d], [a, g], [e, b]]
        val all = ins @ known
        (* (a * g) * d <= (c * b) * g <= (e * b) * d *)
        val first = Q.replace [exchange known (a, d, g)] (use first (times_monotone all [times (a, d), times (c, b), g]))
          (le (times (times (a, g), d), times (times (c, b), g)))
        val second = Q.replace [exchange known (c, g, b), exchange known (e, d, b)] (use second (times_monotone all [times (c, g), times (e, d), b]))
          (le (times (times (c, b), g), times (times (e, b), d)))
        val both = use second (use first (through (List.map (qn all) [[times (a, g), d], [times (c, b), g], [times (e, b), d]])
          [times (times (a, g), d), times (times (c, b), g), times (times (e, b), d)]))
        val less = use both (use d_not (law factor_away all [times (a, g), times (e, b), d]))
      in given [below (one, two), below (two, three)] (by [less, parts_law known (a, b) (e, g)] (below (one, three))) end)))))
  val dense_here = is (dense (Fractions, order)) (for_fractions ["x", "y"]
    (Implies (less order (x, y), Exists ("z", And (In (z, Fractions), And (less order (x, z), less order (z, y)))))) (fn [x_in, y_in] => fn goal =>
    with_parts (x, x_in) ("a", "b") goal (fn [a_in, b_in, _] =>
    with_parts (y, y_in) ("c", "d") (substitute (Ordered (a, b), "x", goal)) (fn [c_in, d_in, d_not] =>
      let
        (* (a + c, b + d) is between (a, b) and (c, d) *)
        val known = [a_in, b_in, c_in, d_in]
        val (top, bottom) = (plus (a, c), plus (b, d))
        val (one, two, middle) = (Ordered (a, b), Ordered (c, d), Ordered (top, bottom))
        val all = [pn known [a, c], pn known [b, d]] @ known
        val [ab, ad, cb, cd] = List.map (qn known) [[a, b], [a, d], [c, b], [c, d]]
        val products = [ab, ad, cb, cd]
        val order_of_two = parts_law known (c, d) (a, b)
        val left = from (below (middle, one)) (fn h =>
          let
            val h = by [h, parts_law all (top, bottom) (a, b)] (le (times (top, b), times (a, bottom)))
            val h = Q.replace [follow [distribute_right known (a, c, b), plus_commute products [times (a, b), times (c, b)]],
                follow [distribute known [a, b, d], plus_commute products [times (a, b), times (a, d)]]] h
              (le (plus (times (c, b), times (a, b)), plus (times (a, d), times (a, b))))
          in use h (law summand_away products [times (c, b), times (a, d), times (a, b)]) end)
        val right = from (below (two, middle)) (fn h =>
          let
            val h = by [h, parts_law all (c, d) (top, bottom)] (le (times (c, bottom), times (top, d)))
            val h = Q.replace [distribute known [c, b, d], distribute_right known (a, c, d)] h
              (le (plus (times (c, b), times (c, d)), plus (times (a, d), times (c, d))))
          in use h (law summand_away products [times (c, b), times (a, d), times (c, d)]) end)
        val inside = pair_in (hd all, hd (tl all), use d_not (law sum_not_zero known [b, d])) (top, bottom)
        fun q z = And (In (z, Fractions), And (less order (one, z), less order (z, two)))
      in from (less order (one, two)) (fn h =>
           witness (middle, "z", q z) (by [h, order_of_two, left, right, inside] (q middle))) end))))

  (* Plus and Times for p and q *)
  val known = List.concat laws
  val proved = A.addition @ A.laws_of_addition @ A.multiplication @ A.laws_of_multiplication @ O.cancellation @ O.laws_of_order
  fun finished (f, th) = is f (List.foldl (fn (a, th) => use a th) (values (close ["p", "q"] (given known th)) [Plus, Times]) proved)
  val fractions_ordered = ListPair.mapEq finished (order_of_fractions ByValue, [compared_here, transitive_here, dense_here])

  val reals =
    let
      fun without th = case List.find (fn known => case statement th of Implies (h, _) => h = statement known | _ => false) fractions_ordered of
          SOME known => without (use known th) | NONE => th
      fun real (p, th) =
        let val th = List.foldl (fn (x, th) => all_elim (Variable x) th) (values th [Fractions, ByValue]) real_names
        in close real_names (is p (without th)) end
    in ListPair.mapEq real (real_laws, C.cuts) end
end;
