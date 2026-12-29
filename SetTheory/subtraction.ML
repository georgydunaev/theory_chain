(* theory_chain/SetTheory/subtraction.ML: subtraction of real numbers that are not negative, proved in Stage04. Load after
   real_numbers.ML and cut_difference.ML. Untrusted: each step is made by S.

   This file proves for fractions what cut_difference.ML needs. The last of these laws is the one of Archimedes: the multiples of a
   positive fraction pass each fraction. *)
structure SubtractionNames =
struct
  local
    open Terms Names CutNames FractionNames RealNames CutDifferenceNames
    fun chain ps q = List.foldr Implies q ps
    val names as [a, b, c] = List.map Variable ["a", "b", "c"]
  in
    val RealDifference = Difference (Fractions, ByValue, FractionSum)                      (* b - a, and 0 if b < a *)
    val real_difference_names = ["a", "b", "c"]
    val real_difference_laws =
      [chain [Real a, Real b] (Real (RealDifference (b, a))),
       chain [Real a, Real b, Inside (a, b)] (Equal (RealSum (a, RealDifference (b, a)), b)),
       chain [Real a, Real b, Inside (b, a)] (Equal (RealDifference (b, a), EmptyClass)),
       chain [Real a, Real b, Real c, Inside (RealSum (a, c), RealSum (b, c))] (Inside (a, b)),
       chain [Real a, Real b, Real c, Equal (RealSum (a, c), RealSum (b, c))] (Equal (a, b))]
  end
end;

functor Subtraction (structure Before : STAGE03 structure S : STAGE04 where type stage03 = Before.theorem
                     val definitions : Kernel.theorem list) :
sig
  (* the premises difference_premises, for FractionSum and zero_fraction *)
  val fractions : S.theorem list
  (* from real_numbers.ML *)
  val product_of_fractions : S.theorem list
  val fractions_distribute : S.theorem
  (* every real_difference_names p, for each p of real_difference_laws *)
  val reals : S.theorem list
end =
struct
  structure RN = RealNumbers (structure Before = Before structure S = S val definitions = definitions)
  structure Cuts = CutDifferences (structure Before = Before structure S = S val definitions = definitions)
  open RN CutDifferenceNames SubtractionNames
  val name = SumFor (p, q)
  val system = (Fractions, order, name)
  val sum_law = value_law sum
  fun apply (s, t) = At name (s, t)
  fun fraction (r, s) = pair (t r, t s)
  fun numbers_in known es = List.map (number_in known) es
  fun result ((a, b), (c, d)) = (a ** d ++ c ** b, b ** d)
  fun value_at known ((a, b), (c, d)) =
    is (Equal (apply (fraction (a, b), fraction (c, d)), fraction (result ((a, b), (c, d))))) (law sum_law (numbers_in known [a, b, c, d]) (List.map t [a, b, c, d]))
  fun order_at known ((a, b), (c, d)) = parts_law (numbers_in known [a, b, c, d]) (t a, t b) (t c, t d)
  fun is_in known (r, s) no = pair_in (number_in known r, number_in known s, no) (t r, t s)
  fun not_zero known (r, s) one two = use two (use one (law product_not_zero (numbers_in known [r, s]) [t r, t s]))
  val (X', Y') = ((A, B), (C, D))
  val one = Inc Zero
  fun not_after_zero known e = law not_after [number_in known e] [t e]                    (* e + 1 is not 0 *)
  (* x is at most y, from an equation (r + more = s) for the products that are compared *)
  fun below_by known (x' as (a, b), y' as (c, d)) more e =
    by [at_most (t (a ** d), t more, t (c ** b)) (number_in known more) e, order_at known (x', y')] (below (fraction x', fraction y'))
  fun positive x = CutDifferenceNames.positive (Fractions, order) x
  val nothing = (Zero, one)                                                               (* the fraction 0 *)
  val nothing_in = is_in [] nothing (not_after_zero [] Zero)
  (* from (the fraction (r, s) is positive): r is not 0; and the reverse *)
  fun numerator known (r, s) th = by [th, from (Equal (t r, zero)) (no_numerator (numbers_in known [r, s]) (t r, t s))] (nonzero (t r))
  fun is_positive known (r, s) no =
    let
      val th = from (least (Fractions, order) (fraction (r, s))) (fn low =>
        let
          val th = is (below (fraction (r, s), fraction nothing)) (use nothing_in (all_elim (fraction nothing) low))
          val th = by [th, order_at known ((r, s), nothing)] (AtMost p (t (r ** one), t (Zero ** s)))
          val th = Q.replace [equation known (r ** one, r), equation known (Zero ** s, Zero)] th (AtMost p (t r, zero))
        in by [no, use th (law only_zero [number_in known r] [t r])] False end)
    in by [th] (positive (fraction (r, s))) end

  val grows_here = is (grows system) (every [x_parts, y_parts] (Implies (positive y, less order (x, apply (x, y))))
    (fn [i1, i2, b_not, i3, i4, d_not] => fn _ => from (positive (fraction Y')) (fn pos =>
      let
        val known = [i1, i2, i3, i4]
        val c_not = numerator known Y' pos
        val xy = result (X', Y')
        val extra = (C ** B) ** B
        val no = from (below (fraction xy, fraction X')) (fn less =>
          let
            val less = by [less, order_at known (xy, X')] (AtMost p (t (#1 xy ** B), t (A ** #2 xy)))
            val same = A ** (B ** D)
            val less = Q.replace [equation known (#1 xy ** B, extra ++ same), equation known (A ** #2 xy, Zero ++ same)] less
              (AtMost p (t (extra ++ same), t (Zero ++ same)))
            val less = use less (law summand_away (numbers_in known [extra, Zero, same]) [t extra, zero, t same])
          in by [use less (law only_zero [number_in known extra] [t extra]), not_zero known (C ** B, B) (not_zero known (C, B) c_not b_not) b_not] False end)
      in Q.replace [value_at known (X', Y')] (by [no] (Not (below (fraction xy, fraction X')))) (less order (fraction X', apply (fraction X', fraction Y'))) end)))

  val has_room_here = is (has_room system) (every [x_parts, y_parts] (Implies (less order (x, y), room system (x, y)))
    (fn [i1, i2, b_not, i3, i4, d_not] => fn _ => from (less order (fraction X', fraction Y')) (fn less_xy =>
      let
        val known = [i1, i2, i3, i4]
        val no = by [less_xy, order_at known (Y', X')] (Not (AtMost p (t (C ** B), t (A ** D))))
      in strictly "k" (t (C ** B), number_in known (C ** B)) (t (A ** D), number_in known (A ** D)) no (fn k_in => fn k_is =>
           let
             (* 1 / n, with n = 2 * b * d *)
             val known = k_in :: known
             val bd = B ** D
             val n = bd ++ bd
             val z' = (one, n)
             val bd_not = not_zero known (B, D) b_not d_not
             val n_not = use bd_not (law sum_not_zero (numbers_in known [bd, bd]) [t bd, t bd])
             val z_in = is_in known z' n_not
             val z_pos = is_positive known z' (not_after_zero [] Zero)
             val xz = result (X', z')
             val xzz as (top, under) = result (xz, z')
             val more = K ** (n ** n)
             val sum = follow [equation known (top ** D ++ more, (A ** D ++ Inc K) ** (n ** n)),
               Q.equal [k_is] (t ((A ** D ++ Inc K) ** (n ** n)), t ((C ** B) ** (n ** n))), equation known ((C ** B) ** (n ** n), C ** under)]
             val low = below_by known (xzz, Y') more sum
             val shape = follow [Q.equal [value_at known (X', z')] (apply (apply (fraction X', fraction z'), fraction z'), apply (fraction xz, fraction z')),
               value_at known (xz, z')]
             fun body z = And (In (z, Fractions), And (positive z, below (apply (apply (fraction X', z), z), fraction Y')))
             val low = Q.replace [shape] low (below (apply (apply (fraction X', fraction z'), fraction z'), fraction Y'))
           in is (room system (fraction X', fraction Y')) (witness (fraction z', "some.z", body (Variable "some.z")) (by [z_in, z_pos, low] (body (fraction z')))) end) end)))

  val subtracts_here = is (subtracts system) (every [x_parts, y_parts] (Implies (below (x, y), rest system (x, y)))
    (fn [i1, i2, b_not, i3, i4, d_not] => fn _ => from (below (fraction X', fraction Y')) (fn less =>
      let
        val known = [i1, i2, i3, i4]
        val less = by [less, order_at known (X', Y')] (AtMost p (t (A ** D), t (C ** B)))
        val goal = rest system (fraction X', fraction Y')
      in difference "w" (t (A ** D), t (C ** B)) less (fn w_in => fn e =>
           let
             (* w / (b * d) *)
             val known = w_in :: known
             val bd = B ** D
             val z' = (W, bd)
             val z_in = is_in known z' (not_zero known (B, D) b_not d_not)
             val xz as (top, under) = result (X', z')
             val same = follow [equation known (top ** D, (A ** D ++ W) ** bd), Q.equal [e] (t ((A ** D ++ W) ** bd), t ((C ** B) ** bd)),
               equation known ((C ** B) ** bd, C ** under)]
             val one = below_by known (xz, Y') Zero (follow [equation known (top ** D ++ Zero, top ** D), same])
             val two = below_by known (Y', xz) Zero (follow [equation known (C ** under ++ Zero, C ** under), turned same])
             fun body z = And (In (z, Fractions), And (below (apply (fraction X', z), fraction Y'), below (fraction Y', apply (fraction X', z))))
             val value = value_at known (X', z')
             val at_z = by [z_in, Q.replace [value] one (below (apply (fraction X', fraction z'), fraction Y')),
               Q.replace [value] two (below (fraction Y', apply (fraction X', fraction z')))] (body (fraction z'))
           in is goal (witness (fraction z', "some.z", body (Variable "some.z")) at_z) end) end)))

  val archimedean_here = is (archimedean (Fractions, order, name, zero_fraction)) (every [x_parts, y_parts]
    (Implies (positive x, multiples (Fractions, order, name, zero_fraction) (x, y)))
    (fn [i1, i2, b_not, i3, i4, d_not] => fn _ => from (positive (fraction X')) (fn pos =>
      let
        val known = [i1, i2, i3, i4]
        val a_not = numerator known X' pos
        val s = Variable "s"
        val z' = Variable "op.z"
        val down = closed_down (Fractions, order) s
        val step = every_in Fractions [z'] (Implies (In (z', s), In (apply (z', fraction X'), s)))
        val premises = [down, In (zero_fraction, s), step]
        val [down, start, step] = List.map assume premises
        (* x' in s, from y' in s and x' <= y' *)
        fun lower (x, x_f) (y, y_in) less = use less (is (Implies (below (x, y), In (x, s))) (use y_in (all_elim y (use x_f (all_elim x down)))))
        fun multiple k = (k ** A, B)                                                       (* k * (a / b) = (k * a) / b *)
        fun f k = In (fraction (multiple (N k)), s)
        fun inside known k = is_in known (multiple k) b_not
        val first = lower (fraction (multiple Zero), inside known Zero) (zero_fraction, is (In (zero_fraction, s)) start)
          (below_by known (multiple Zero, nothing) Zero (equation known (((Zero ** A) ** one) ++ Zero, Zero ** B)))
        fun next n_in before_it =
          let
            val known = n_in :: known
            val m = multiple (N n)
            val sum as (top, under) = result (m, X')
            val th = is (In (apply (fraction m, fraction X'), s)) (use before_it (use (inside known (N n)) (all_elim (fraction m) step)))
            val th = Q.replace [value_at known (m, X')] th (In (fraction sum, s))
            val m' = multiple (Inc (N n))
          in lower (fraction m', inside known (Inc (N n))) (fraction sum, th)
               (below_by known (m', sum) Zero (equation known ((#1 m' ** under) ++ Zero, top ** B))) end
        val all = M.induction ("n", f n) first (is (Forall ("n", Implies (number n, Implies (f n, f (after n)))))
          (generalisation "n" (from (number n) (fn n_in => from (f n) (fn before_it => is (f (After n)) (next n_in before_it))))))
        (* c / d is at most (c * b) * (a / b), because a * d is q + 1 *)
        val k = C ** B
        val ad = A ** D
        val high = one_before "k" (t ad, number_in known ad) (not_zero known (A, D) a_not d_not) (fn q_in => fn e =>
          let
            val known = q_in :: known
            val m = multiple k
            val sum = follow [equation known (C ** B ++ (C ** B) ** K, (C ** B) ** Inc K), Q.equal [turned e] (t ((C ** B) ** Inc K), t ((C ** B) ** ad)),
              equation known ((C ** B) ** ad, #1 m ** D)]
          in below_by known (Y', m) ((C ** B) ** K) sum end)
        val m_in = is (In (fraction (multiple k), s)) (law all [number_in known k] [t k])
        val th = lower (fraction Y', is_in known Y' d_not) (fraction (multiple k), m_in) high
      in is (multiples (Fractions, order, name, zero_fraction) (fraction X', fraction Y')) (generalisation "s" (given premises th)) end)))

  val zero_is_least = no_numerator [zero_in, number_in [] one] (zero, t one) (Q.reflexive zero)
  val more_laws = [zero_is_least, grows_here, has_room_here, subtracts_here, archimedean_here]
  val all_premises = difference_premises (Fractions, ByValue, FractionSum, zero_fraction)
  val fractions = sum_of_fractions @ ListPair.mapEq finished (List.drop (all_premises, 9), more_laws)
  val reals =
    let fun real (p, th) =
          close real_difference_names (is p (List.foldl (fn (known, th) => use known th) (values th [Fractions, ByValue, FractionSum, zero_fraction, a, b, c]) fractions))
    in ListPair.mapEq real (real_difference_laws, Cuts.differences) end
end;
