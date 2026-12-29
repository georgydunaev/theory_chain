(* theory_chain/SetTheory/real_numbers.ML: addition and multiplication of fractions and of real numbers that are not negative, proved
   in Stage04. Load after fractions.ML, cut_operations.ML and sums.ML. Untrusted: each step is made by S.

   (a, b) + (c, d) = (a * d + c * b, b * d) and (a, b) * (c, d) = (a * c, b * d). Both operations have the laws that
   cut_operations.ML needs, so they give operations on the cuts of fractions, which are the real numbers. *)
structure RealNames =
struct
  local
    open Terms Names RelationNames NumberNames ArithmeticNames CutNames FractionNames CutOperationNames Symbols
    val names = ["frac.a", "frac.b", "frac.c", "frac.d"]
    val [a, b, c, d] = List.map Variable names
    val (p, q) = (Variable "frac.p", Variable "frac.q")
    fun ands ps = case ps of [p] => p | p :: ps => And (p, ands ps) | [] => Not False
  in
    fun top_of_sum p q (a, b, c, d) = At p (At q (a, d), At q (c, b))
    fun top_of_product _ q (a, _, c, _) = At q (a, c)
    (* w is a pair of fractions (a, b), (c, d), and z is (top, b * d) *)
    fun is_result top (w, z) (a, b, c, d) = ands [number a, number b, number c, number d,
      Equal (w, Ordered (Ordered (a, b), Ordered (c, d))), Equal (z, Ordered (top (a, b, c, d), At q (b, d)))]
    fun operation name top = symbol name ["frac.p", "frac.q"]
      (Pairs [p, q] (fn (w, z) => List.foldr Exists (is_result (top p q) (w, z) (a, b, c, d)) names))
    fun SumFor (p, q) = operation "fraction_sum" top_of_sum [p, q]
    fun ProductFor (p, q) = operation "fraction_product" top_of_product [p, q]
    val FractionSum = SumFor (Plus, Times)
    val FractionProduct = ProductFor (Plus, Times)
    val zero_fraction = Ordered (zero, After zero)
    val one_fraction = Ordered (After zero, After zero)
    (* the real number of a fraction, and a + b, a * b for real numbers *)
    val RealOf = Below (Fractions, ByValue)
    val RealSum = Combined (Fractions, ByValue, FractionSum)
    val RealProduct = Combined (Fractions, ByValue, FractionProduct)
    (* the theorems, for all a, b, c, x, y. o: the operation on fractions, both: on real numbers, e: the neutral fraction *)
    val law_names = ["a", "b", "c", "x", "y"]
    fun operation_on_reals (o', both, e) =
      let
        val [a, b, c, x, y] = List.map Variable law_names
        fun chain ps q = List.foldr Implies q ps
      in
        [chain [Real a, Real b] (Real (both (a, b))),
         chain [Real a, Real b] (Equal (both (a, b), both (b, a))),
         chain [Real a, Real b, Real c] (Equal (both (both (a, b), c), both (a, both (b, c)))),
         Implies (Inside (a, b), Inside (both (a, c), both (b, c))),
         Implies (Real a, Equal (both (a, RealOf e), a)),
         chain [In (x, Fractions), In (y, Fractions)] (Equal (both (RealOf x, RealOf y), RealOf (At o' (x, y))))]
      end
    val sum_laws = operation_on_reals (FractionSum, RealSum, zero_fraction)
    val product_laws = operation_on_reals (FractionProduct, RealProduct, one_fraction)
  end
end;

(* sum_of_fractions, product_of_fractions: the laws of cut_operations.ML for the two operations on fractions, and that 0 or 1 is
   neutral. fractions_distribute: distributes (Fractions, ByValue, FractionSum, FractionProduct). sum_of_reals, product_of_reals:
   every law_names p, for each p of sum_laws and product_laws. The steps with fractions are also used in subtraction.ML *)
functor RealNumbers (structure Before : STAGE03 structure S : STAGE04 where type stage03 = Before.theorem
                     val definitions : Kernel.theorem list) =
struct
  structure F = FractionLaws (structure Before = Before structure S = S val definitions = definitions)
  structure Operations = CutOperations (structure Before = Before structure S = S val definitions = definitions)
  structure E = Sums (structure Before = Before structure S = S val definitions = definitions)
  open F RealNames CutOperationNames E
  val [h, j, k, w] = List.map Variable ["h", "j", "k", "w"]
  val [A, B, C, D, G, H, K, W, EE] = List.map N [a, b, c, d, g, h, k, w, e]                 (* the same as expressions *)
  val t = term_of
  fun nonzero s = Not (Equal (s, zero))

  (* ---- numbers, for p and q ---- *)
  structure M = Numbers (structure Before = Before structure S = S val definitions = definitions)
  val predecessor =                                             (* if n is not 0, then (n = h + 1) for some number h *)
    let
      fun some n = Exists ("h", And (number h, Equal (n, After h)))
      fun f n = Implies (nonzero n, some n)
      val first = by [Q.reflexive zero] (f zero)
      val next = witness (n, "h", And (number h, Equal (After n, After h))) (by [at_n, Q.reflexive (After n)] (And (number n, Equal (After n, After n))))
    in M.induction ("n", f n) first (is (Forall ("n", Implies (number n, Implies (f n, f (after n)))))
         (generalisation "n" (given [number n, f n] (by [next] (f (After n)))))) end
  fun one_before x (n, n_in) no proof =
    take x (use no (use n_in (values predecessor [n]))) (fn th => proof (by [th] (number (Variable x))) (by [th] (Equal (n, After (Variable x)))))
  (* from (s is at most t): a proof from (x is a number) and (s + x = t) *)
  fun difference x (s, t) th proof =
    take x (is (AtMost p (s, t)) th) (fn h => proof (by [h] (number (Variable x))) (by [h] (Equal (At p (s, Variable x), t))))
  fun at_most (s, r, t) r_in e =                           (* from (s + r = t): s is at most t *)
    let val z' = "some.z"
        fun body z = And (number z, Equal (At p (s, z), t))
    in is (AtMost p (s, t)) (witness (r, z', body (Variable z')) (by [r_in, e] (body r))) end
  val only_zero = for_numbers ["n"] (from (le (n, zero)) (fn less =>
    use (is (le (zero, n)) (zero_least [at_n] [n])) (use less (antisymmetric [at_n, zero_in] [n, zero]))))
  (* if m is not at most n, then (n + (k + 1) = m) for some number k *)
  fun strictly x (m, m_in) (n, n_in) no proof =
    let val less = by [no, total [m_in, n_in] [m, n]] (le (n, m))
    in difference "difference" (n, m) less (fn c_in => fn e =>
         let
           val c = Variable "difference"
           val not_zero = by [no, from (Equal (c, zero)) (fn e' =>
             Q.replace [follow [turned (p0 [n_in] [n]), Q.equal [e'] (At p (n, zero), At p (n, c)), e]] (reflexive [n_in] [n]) (le (m, n)))] (nonzero c)
         in one_before x (c, c_in) not_zero (fn k_in => fn e' =>
              proof k_in (Q.replace [e'] e (Equal (At p (n, After (Variable x)), m)))) end) end
  fun law_of_zero known e = is (AtMost p (zero, t e)) (zero_least [number_in known e] [t e])          (* 0 is at most e *)
  val product_not_zero = for_numbers ["m", "n"] (given [nonzero m, nonzero n]
    let
      val known = [at_m, at_n, zero_in]
      val th = cancel_factor known [m, zero, n]
      val none = equation known (Zero ** N n, Zero)
      val back = from (Equal (times (m, n), zero)) (fn e => follow [e, turned none])
    in by [assume (nonzero m), assume (nonzero n), th, back] (nonzero (times (m, n))) end)
  val not_after = is (numbers ["n"] (nonzero (After n))) M.after_is_not_zero

  (* ---- an operation on fractions ---- *)
  (* The numerator of the result, as terms and as expressions. For the order: if a * d + w = c * b, then
     top (a, b, e, g) * (d * g) + more = middle (a * d + w), and middle (c * b) = top (c, d, e, g) * (b * g). For "continuous": factor *)
  type operation = {name : term, top : term * term * term * term -> term,
    shape : expression * expression * expression * expression -> expression, neutral : expression,
    more : expression, middle : expression -> expression, factor : expression}
  val sum : operation = {name = SumFor (p, q), top = top_of_sum p q, shape = fn (a, b, c, d) => a ** d ++ c ** b, neutral = Zero,
    more = W ** (G ** G), middle = fn x => x ** (G ** G) ++ (EE ** B) ** (D ** G), factor = D ** G}
  val product : operation = {name = ProductFor (p, q), top = top_of_product p q, shape = fn (a, _, c, _) => a ** c, neutral = Inc Zero,
    more = W ** (EE ** G), middle = fn x => x ** (EE ** G), factor = C ** G}

  fun pair (r, s) = Ordered (r, s)
  (* for each operation: (all a, b, c, d) the value for (a, b) and (c, d) is (top, b * d) *)
  fun value_law ({name, top, shape, ...} : operation) =
    let
      val names = ["some.a", "some.b", "some.c", "some.d"]
      val [a', b', c', d'] = List.map Variable names
      fun body (x, y) (a, b, c, d) = And (number a, And (number b, And (number c, And (number d,
        And (Equal (x, pair (pair (a, b), pair (c, d))), Equal (y, pair (top (a, b, c, d), times (b, d))))))))
      fun some (x, y) = List.foldr Exists (body (x, y) (a', b', c', d')) names
      val pairs = X.in_pairs [p, q] some
      fun at_pair (s, t) = at [s, t] pairs (chain [Set s, Set t] (Iff (In (Ordered (s, t), name), some (s, t))))
      fun with_four (s, t) th [k1, k2, k3, k4] proof =
        let val new as [n1, n2, n3, n4] = List.map Variable [k1, k2, k3, k4]
        in take k1 th (fn h => take k2 h (fn h => take k3 h (fn h => take k4 h (fn h =>
             let val h = is (body (s, t) (n1, n2, n3, n4)) h
             in proof (List.map (fn n => by [h] (number n)) new) (by [h] (Equal (s, pair (pair (n1, n2), pair (n3, n4)))))
                  (by [h] (Equal (t, pair (top (n1, n2, n3, n4), times (n2, n4))))) end)))) end
        | with_four _ _ _ _ = raise Fail "with_four"
      fun same_parts (s, t, s', t') ins e =
        let val both = And (Equal (s, s'), Equal (t, t'))
            val th = by (e :: at [s, t, s', t'] X.ordered_equal (chain [Set s, Set t, Set s', Set t', Equal (pair (s, t), pair (s', t'))] both) :: ins) both
        in (and_left th, and_right th) end
      val function = is (Function name) (close ["x", "y", "z"] (given [Set x, Set y, Set z, In (pair (x, y), name), In (pair (x, z), name)]
        let
          val [x_set, y_set, z_set, one, two] = List.map assume [Set x, Set y, Set z, In (pair (x, y), name), In (pair (x, z), name)]
          val one = by [x_set, y_set, one, at_pair (x, y)] (some (x, y))
          val two = by [x_set, z_set, two, at_pair (x, z)] (some (x, z))
        in with_four (x, y) one ["a", "b", "c", "d"] (fn [i1, i2, i3, i4] => fn e1 => fn y_is =>
             with_four (x, z) two ["a'", "b'", "c'", "d'"] (fn [j1, j2, j3, j4] => fn e2 => fn z_is =>
               let
                 val [a', b', c', d'] = List.map Variable ["a'", "b'", "c'", "d'"]
                 val (left, right) = same_parts (pair (a, b), pair (c, d), pair (a', b'), pair (c', d'))
                   [pair_set (i1, i2) (a, b), pair_set (i3, i4) (c, d), pair_set (j1, j2) (a', b'), pair_set (j3, j4) (c', d')] (follow [turned e1, e2])
                 val (ea, eb) = same_parts (a, b, a', b') (List.map set [i1, i2, j1, j2]) left
                 val (ec, ed) = same_parts (c, d, c', d') (List.map set [i3, i4, j3, j4]) right
               in follow [y_is, Q.equal [ea, eb, ec, ed] (pair (top (a, b, c, d), times (b, d)), pair (top (a', b', c', d'), times (b', d'))), turned z_is] end)) end))
      val ins = [at_a, at_b, at_c, at_d]
      val w = pair (pair (a, b), pair (c, d))
      val (above, below) = (shape (A, B, C, D), B ** D)
      val r = pair (t above, t below)
      val r_set = pair_set (number_in ins above, number_in ins below) (t above, t below)
      val w_set = by [N.ordered_is_set (pair (a, b), pair (c, d)), pair_set (at_a, at_b) (a, b), pair_set (at_c, at_d) (c, d)] (Set w)
      fun open_some done [] = by (Q.reflexive w :: Q.reflexive r :: ins) (body (w, r) (a, b, c, d))
        | open_some done ((s, x) :: rest) =
            let val all = done @ [s] val vs = List.map (Variable o #2) rest
                val [n1, n2, n3, n4] = done @ [Variable x] @ vs
            in witness (s, x, List.foldr Exists (body (w, r) (n1, n2, n3, n4)) (List.map #2 rest)) (open_some all rest) end
      val holds = open_some [] (ListPair.zip ([a, b, c, d], names))
      val value = at [name, w, r] X.value (chain [Function name, Set w, Set r, In (Ordered (w, r), name)] (Equal (Value (name, w), r)))
      val th = by [function, w_set, r_set, holds, at_pair (w, r), value] (Equal (Value (name, w), r))
    in for_numbers ["a", "b", "c", "d"] (is (Equal (At name (pair (a, b), pair (c, d)), r)) th) end

  (* a goal for fractions x, y, ..., from a proof for pairs. xs: (x, (x in Fractions), names of its parts) *)
  fun by_pairs [] goal proof = proof [] goal
    | by_pairs ((x, x_in, (a, b)) :: rest) goal proof =
        with_parts (Variable x, x_in) (a, b) goal (fn ins =>
          by_pairs rest (substitute (pair (Variable a, Variable b), x, goal)) (fn all => proof (ins @ all)))
  fun every xs goal proof =
    for_fractions (List.map #1 xs) goal (fn ins => fn goal =>
      by_pairs (ListPair.map (fn ((x, parts), x_in) => (x, x_in, parts)) (xs, ins)) goal proof)
  val (x_parts, y_parts, z_parts) = (("x", ("a", "b")), ("y", ("c", "d")), ("z", ("e", "g")))

  (* from (r = 0): the fraction (r, s) is a least element. known: r and s are numbers *)
  fun no_numerator known (r, s) e =
    is (least (Fractions, order) (pair (r, s))) (every [("s", ("i", "j"))] (below (pair (r, s), Variable "s")) (fn [i_in, j_in, _] => fn _ =>
      let
        val (known, i, j) = (i_in :: j_in :: known, N (Variable "i"), N (Variable "j"))
        val none = follow [Q.equal [e] (t (N r ** j), t (Zero ** j)), equation known (Zero ** j, Zero)]
        val th = Q.replace [turned none] (law_of_zero known (i ** N s)) (AtMost p (t (N r ** j), t (i ** N s)))
      in by [th, parts_law (List.map (number_in known) [N r, N s, i, j]) (r, s) (t i, t j)] (below (pair (r, s), pair (t i, t j))) end))

  fun laws_of (operation as {name, top, shape, neutral, more, middle, factor} : operation) =
    let
      val value = value_law operation
      val system = (Fractions, order, name)
      fun apply (s, t) = At name (s, t)
      (* fractions as pairs of expressions *)
      fun fraction (r, s) = pair (t r, t s)
      fun result ((a, b), (c, d)) = (shape (a, b, c, d), b ** d)
      fun numbers_in known es = List.map (number_in known) es
      fun value_at known ((a, b), (c, d)) =
        is (Equal (apply (fraction (a, b), fraction (c, d)), fraction (result ((a, b), (c, d))))) (law value (numbers_in known [a, b, c, d]) (List.map t [a, b, c, d]))
      fun same_fraction known ((r, s), (r', s')) = Q.equal [equation known (r, r'), equation known (s, s')] (fraction (r, s), fraction (r', s'))
      (* (((a, b) is at most (c, d)) iff (a * d is at most c * b)) *)
      fun order_at known ((a, b), (c, d)) =
        parts_law (numbers_in known [a, b, c, d]) (t a, t b) (t c, t d)
      fun is_in known (r, s) no = pair_in (number_in known r, number_in known s, no) (t r, t s)
      fun not_zero known (r, s) one two = use two (use one (law product_not_zero (numbers_in known [r, s]) [t r, t s]))
      val (X', Y', Z') = ((A, B), (C, D), (EE, G))

      val closed_here = is (closed system) (every [x_parts, y_parts] (In (apply (x, y), Fractions)) (fn [i1, i2, b_not, i3, i4, d_not] => fn goal =>
        let val known = [i1, i2, i3, i4]
        in Q.replace [value_at known (X', Y')] (is_in known (result (X', Y')) (not_zero known (B, D) b_not d_not)) goal end))
      val commutes_here = is (commutes system) (every [x_parts, y_parts] (Equal (apply (x, y), apply (y, x))) (fn [i1, i2, _, i3, i4, _] => fn _ =>
        let val known = [i1, i2, i3, i4]
        in follow [value_at known (X', Y'), same_fraction known (result (X', Y'), result (Y', X')), turned (value_at known (Y', X'))] end))
      val associates_here = is (associates system) (every [x_parts, y_parts, z_parts] (Equal (apply (apply (x, y), z), apply (x, apply (y, z))))
        (fn [i1, i2, _, i3, i4, _, i5, i6, _] => fn _ =>
          let
            val known = [i1, i2, i3, i4, i5, i6]
            val [one, two, three] = List.map fraction [X', Y', Z']
            val (xy, yz) = (result (X', Y'), result (Y', Z'))
          in follow [Q.equal [value_at known (X', Y')] (apply (apply (one, two), three), apply (fraction xy, three)), value_at known (xy, Z'),
               same_fraction known (result (xy, Z'), result (X', yz)), turned (value_at known (X', yz)),
               Q.equal [value_at known (Y', Z')] (apply (one, fraction yz), apply (one, apply (two, three)))] end))
      val keeps_order_here = is (keeps_order system) (every [x_parts, y_parts, z_parts] (Implies (below (x, y), below (apply (x, z), apply (y, z))))
        (fn [i1, i2, _, i3, i4, _, i5, i6, _] => fn goal => from (below (pair (a, b), pair (c, d))) (fn less =>
          let
            val known = [i1, i2, i3, i4, i5, i6]
            val (xz, yz) = (result (X', Z'), result (Y', Z'))
            val less = by [less, order_at known (X', Y')] (AtMost p (t (A ** D), t (C ** B)))
            val th = difference "w" (t (A ** D), t (C ** B)) less (fn w_in => fn e =>
              let
                val known = w_in :: known
                val (left, right) = (#1 xz ** #2 yz, #1 yz ** #2 xz)
                (* the common factors g * g are not cancelled *)
                val sum = follow [equation known (left ++ more, middle (A ** D ++ W)),
                  Q.equal [e] (t (middle (A ** D ++ W)), t (middle (C ** B))), equation known (middle (C ** B), right)]
              in at_most (t left, t more, t right) (number_in known more) sum end)
            val th = by [th, order_at known (xz, yz)] (below (fraction xz, fraction yz))
          in Q.replace [value_at known (X', Z'), value_at known (Y', Z')] th
               (below (apply (pair (a, b), pair (e, g)), apply (pair (c, d), pair (e, g)))) end)))

      val continuous_here = is (continuous system) (every [x_parts, y_parts, z_parts]
        (Implies (less order (z, apply (x, y)), smaller system (x, y, z)))
        (fn [i1, i2, b_not, i3, i4, d_not, i5, i6, g_not] => fn _ =>
          let
            val known = [i1, i2, i3, i4, i5, i6]
            val [one, two, three] = List.map fraction [X', Y', Z']
            val premise = less order (three, apply (one, two))
            fun body u = And (In (u, Fractions), And (Or (less order (u, one), least (Fractions, order) u), less order (three, apply (u, two))))
            val goal = smaller system (one, two, three)
            fun found (u, u_in, small, near) =
              is goal (witness (u, "some.u", body (Variable "some.u")) (by [u_in, small, near] (body u)))
            val one_in = is_in known X' b_not
            (* the numerator of x is 0: x is a least element *)
            val first = from (Equal (a, zero)) (fn e =>
              let val low = no_numerator known (a, b) e
              in found (one, one_in, by [low] (Or (less order (one, one), least (Fractions, order) one)), assume premise) end)
            (* it is h + 1: with n = factor + 1 and j = h * n + factor, u = (j, b * n) *)
            val second = from (nonzero a) (fn a_not => one_before "h" (a, i1) a_not (fn h_in => fn a_is =>
              let
                val known = h_in :: known
                val xy = result (X', Y')
                val no = Q.replace [value_at known (X', Y')] (assume premise) (Not (below (fraction xy, three)))
                val (left, right) = (#1 xy ** G, EE ** #2 xy)
                val no = by [no, order_at known (xy, Z')] (Not (AtMost p (t left, t right)))
              in strictly "k" (t left, number_in known left) (t right, number_in known right) no (fn k_in => fn k_is =>
                   let
                     val known = k_in :: known
                     val n = Inc factor
                     val j = H ** n ++ factor
                     val u as (_, under) = (j, B ** n)
                     val n_not = law not_after [number_in known factor] [t factor]
                     val u_in = is_in known u (not_zero known (B, n) b_not n_not)
                     (* u < x, because a * (b * n) = b + j * b *)
                     val small = from (below (one, fraction u)) (fn less =>
                       let
                         val less = by [less, order_at known (X', u)] (AtMost p (t (A ** under), t (j ** B)))
                         val shape = follow [Q.equal [a_is] (t (A ** under), t (Inc H ** under)), equation known (Inc H ** under, B ++ j ** B)]
                         val less = Q.replace [shape, equation known (j ** B, Zero ++ j ** B)] less (AtMost p (t (B ++ j ** B), t (Zero ++ j ** B)))
                         val less = use less (law summand_away (numbers_in known [B, Zero, j ** B]) [b, zero, t (j ** B)])
                       in by [b_not, use less (law only_zero [i2] [b])] False end)
                     (* z < u o y *)
                     val uy = result (u, Y')
                     val (left', right') = (#1 uy ** G, EE ** #2 uy)
                     val more = Inc (K ** n)
                     val whole = Q.equal [k_is] (t ((right ++ Inc K) ** n), t (left ** n))
                     val with_h = (shape (Inc H, B, C, D) ** G) ** n
                     val sum = follow [equation known (left' ++ factor, with_h), Q.equal [a_is] (t with_h, t (left ** n)), turned whole,
                       equation known ((right ++ Inc K) ** n, (right' ++ more) ++ factor)]
                     val sum = use sum (cancel (numbers_in known [left', right' ++ more, factor]) (List.map t [left', right' ++ more, factor]))
                     val near = from (below (fraction uy, three)) (fn less =>
                       let
                         val less = by [less, order_at known (uy, Z')] (AtMost p (t left', t right'))
                         val less = Q.replace [follow [sum, equation known (right' ++ more, more ++ right')], equation known (right', Zero ++ right')] less
                           (AtMost p (t (more ++ right'), t (Zero ++ right')))
                         val less = use less (law summand_away (numbers_in known [more, Zero, right']) [t more, zero, t right'])
                       in by [use less (law only_zero [number_in known more] [t more]), law not_after [number_in known (K ** n)] [t (K ** n)]] False end)
                     val near = Q.replace [value_at known (u, Y')] (by [near] (Not (below (fraction uy, three)))) (less order (three, apply (fraction u, two)))
                   in found (fraction u, u_in, by [small] (Or (less order (fraction u, one), least (Fractions, order) (fraction u))), near) end) end))
          in from premise (fn _ => by [first, second] goal) end))
      val unit = (neutral, Inc Zero)
      val neutral_here =
        let
          val inside = is_in [] unit (law not_after [zero_in] [zero])
          val same = every [y_parts] (Equal (apply (y, fraction unit), y)) (fn [i3, i4, _] => fn _ =>
            follow [value_at [i3, i4] (Y', unit), same_fraction [i3, i4] (result (Y', unit), Y')])
          val goal = CutOperationNames.neutral system (fraction unit)
        in case goal of
             Implies (Implies (_, Implies (all, _)), _) => by [inside, is all same] goal
           | _ => raise Fail "neutral" end
      val laws = [compared_here, transitive_here, dense_here, closed_here, commutes_here, associates_here, keeps_order_here, continuous_here, neutral_here]
      (* with Plus and Times for p and q *)
      fun statements o' = operation_laws (Fractions, ByValue, o') @ [CutOperationNames.neutral (Fractions, ByValue, o') (fraction unit)]
    in (fn o' => ListPair.mapEq finished (statements o', laws), fraction unit) end

  (* the theorems for real numbers. laws: the 8 laws of the operation, and that unit is neutral *)
  fun for_reals (laws, o', unit) statements =
    let
      val (order_and_operation, is_neutral) = (List.take (laws, 8), List.nth (laws, 8))
      fun real (i, (p, th)) =
        let
          (* the 5th law is about the neutral element: unit in place of x *)
          val terms = [Fractions, ByValue, o', a, b, c, if i = 5 then unit else x, y]
          val th = List.foldl (fn (known, th) => use known th) (values th terms) order_and_operation
          val th = if i = 5 then from (Real a) (fn h => use is_neutral (use h th)) else th
        in close law_names (is p th) end
    in ListPair.mapEq real (List.tabulate (List.length statements, fn i => i + 1), ListPair.zipEq (statements, Operations.combined)) end
  val (sum_for, zero_unit) = laws_of sum
  val sum_of_fractions = sum_for FractionSum
  val (product_for, one_unit) = laws_of product
  val product_of_fractions = product_for FractionProduct
  val fractions_distribute =
    let
      val (s, m) = (#name sum, #name product)
      val (sum_law, product_law) = (value_law sum, value_law product)
      val distributes_here = is (distributes (Fractions, order, s, m)) (every [x_parts, y_parts, z_parts]
        (let val (one, two) = both_sides (s, m) (x, y, z) in And (below (one, two), below (two, one)) end)
        (fn [i1, i2, _, i3, i4, _, i5, i6, _] => fn goal =>
          let
            val known = [i1, i2, i3, i4, i5, i6]
            val [X', Y', Z'] = [(A, B), (C, D), (EE, G)]
            fun fraction (r, s) = pair (t r, t s)
            (* the equation for an operation and two fractions, and its result *)
            fun result ({shape, ...} : operation) th ((a, b), (c, d)) =
              (law th (List.map (number_in known) [a, b, c, d]) (List.map t [a, b, c, d]), (shape (a, b, c, d), b ** d))
            val (e1, yz) = result sum sum_law (Y', Z')
            val (e2, left) = result product product_law (X', yz)
            val (e3, xy) = result product product_law (X', Y')
            val (e4, xz) = result product product_law (X', Z')
            val (e5, right) = result sum sum_law (xy, xz)
            fun at_most (l, r) =
              let
                val (u, v) = (#1 l ** #2 r, #1 r ** #2 l)
                val less = Q.replace [equation known (u, v)] (reflexive [number_in known u] [t u]) (AtMost p (t u, t v))
              in by [less, parts_law (List.map (number_in known) [#1 l, #2 l, #1 r, #2 r]) (t (#1 l), t (#2 l)) (t (#1 r), t (#2 r))]
                   (below (fraction l, fraction r)) end
            val two = and_intro (at_most (left, right)) (at_most (right, left))
            val (one, one', one'') = (fraction X', fraction Y', fraction Z')
            val whole = follow [Q.equal [e1] (At m (one, At s (one', one'')), At m (one, fraction yz)), e2]
            val whole' = follow [Q.equal [e3, e4] (At s (At m (one, one'), At m (one, one'')), At s (fraction xy, fraction xz)), e5]
          in Q.replace [whole, whole'] two goal end))
    in finished (distributes (Fractions, ByValue, FractionSum, FractionProduct), distributes_here) end
  val sum_of_reals = for_reals (sum_of_fractions, FractionSum, zero_unit) sum_laws
  val product_of_reals = for_reals (product_of_fractions, FractionProduct, one_unit) product_laws
end;
