(* theory_chain/SetTheory/division.ML: 1 / x for all real numbers, also the negative ones, proved in Stage04. Load after signed.ML and
   reciprocal.ML. Untrusted: each step is made by S.

   A number x with a sign has the parts a - b and b - a, and one of them is empty. 1 / x has the reciprocals of these parts, and
   the reciprocal of the empty cut is empty. So x * (1 / x) = 1 if x is not 0, and 1 / 0 = 0. *)
structure DivisionNames =
struct
  local
    open Terms Names NumberNames CutNames FractionNames CutOperationNames RealNames CutDifferenceNames ReciprocalNames SignedNames
    val v = Variable
    fun chain ps q = List.foldr Implies q ps
  in
    fun reciprocal_body [f, r, s, m, i, x] = Signed {f = f, r = r, s = s, m = m, n = zero, i = i}  (* n is not used *)
          (Inverse (f, r, m, i) (Plus_part x), Inverse (f, r, m, i) (Minus_part x))
      | reciprocal_body _ = raise Fail "reciprocal_body"
    val reciprocal = once_class "reciprocal" 6 reciprocal_body
    fun Reciprocal ({f, r, s, m, i, ...} : system) x = reciprocal [f, r, s, m, i, x]      (* 1 / x, and 0 if x is 0 *)
    fun division_premises ({f, r, s, m, n, i} : system) = reciprocal_premises (f, r, s, m, n, i)
    (* the theorems, for all x, y, a *)
    val division_names = ["x", "y", "a"]
    fun division_laws (k as {f, r, m, i, ...} : system) =
      let
        val [x, y, a] = List.map v division_names
        val (is, product, of_cut, over) = (IsSigned k, SignedProduct k, SignedOf k, Reciprocal k)
        val (zero, one) = (of_cut (Zero_cut k), of_cut (One_cut k))
        fun not_zero t = Not (Equal (t, zero))
      in
        [("1 / x has a sign", Implies (is x, is (over x))),
         ("x * (1 / x) = 1", chain [is x, not_zero x] (Equal (product (x, over x), one))),
         ("1 / 0 = 0", Equal (over zero, zero)),
         ("1 is not 0", not_zero one),
         ("(x * (1 / y)) * y = x", chain [is x, is y, not_zero y] (Equal (product (product (x, over y), y), x))),
         ("x * y = 0 gives x = 0 or y = 0", chain [is x, is y, Equal (product (x, y), zero)] (Or (Equal (x, zero), Equal (y, zero)))),
         ("the reciprocal of a cut", Implies (Cut (f, r) a, Equal (over (of_cut a), of_cut (Inverse (f, r, m, i) a))))]
      end
  end
end;

functor DividedCuts (structure Before : STAGE03 structure S : STAGE04 where type stage03 = Before.theorem
                     val definitions : Kernel.theorem list) :
sig
  (* every system_names (chain (division_premises variables) (every division_names p)), for each p of division_laws variables *)
  val general : S.theorem list
end =
struct
  structure Numbers = SignedCuts (structure Before = Before structure S = S val definitions = definitions)
  structure Inverses = CutReciprocals (structure Before = Before structure S = S val definitions = definitions)
  open Numbers ReciprocalNames DivisionNames
  (* ---- the laws of the reciprocal of a cut, for the variables f, r, s, m, n, i ---- *)
  val premises = List.map assume (division_premises k)
  fun find p = case List.find (fn th => statement th = p) premises of SOME th => th | NONE => raise Fail "division: an unknown premise"
  fun inv t = Inverse (f, r, m, i) t
  fun inverse_law j t p = is p (List.foldl (fn (h, th) => fit h th) (values (List.nth (Inverses.reciprocals, j)) [f, r, s, m, n, i, t]) premises)
  val inverse_cut = close ["a"] (inverse_law 0 a (Implies (cut a, cut (inv a))))
  fun inverse_in (t, t_in) = is (cut (inv t)) (fit t_in (values inverse_cut [t]))
  val inverse_empty = inverse_law 1 a (Equal (inv EmptyClass, EmptyClass))
  val inverse_product = close ["a"] (inverse_law 2 a (chain [cut a, Not (Equal (a, EmptyClass))] (Equal (times (a, inv a), #1 one'))))
  val one_not_empty = inverse_law 3 a (Not (Equal (#1 one', EmptyClass)))
  (* the reciprocal of the cut 0 *)
  val inverse_zero = Q.replace [empty] inverse_empty (Equal (inv (#1 zero'), #1 zero'))

  (* ---- the reciprocal of a pair ---- *)
  val opens = open_once "reciprocal" 6 (fn [f, r, s, m, i, x] => Reciprocal {f = f, r = r, s = s, m = m, n = n, i = i} x | _ => raise Fail "") reciprocal_body
  val (part1, part2) = (minus (a, b), minus (b, a))
  val x_pair = Signed k (a, b)
  val [in_part1, in_part2] = in1                           (* the parts of the pair (a, b) are cuts *)
  val (in_inv1, in_inv2) = (inverse_in (part1, in_part1), inverse_in (part2, in_part2))
  fun over t = Reciprocal k t
  (* 1 / (a, b) = (1 / (a - b), 1 / (b - a)) *)
  val over_pair = cuts ["a", "b"] (follow [is (Equal (over x_pair, reciprocal_body [f, r, s, m, i, x_pair])) (values opens [f, r, s, m, i, x_pair]),
    Q.equal [plus_part (a, b), minus_part (a, b)] (reciprocal_body [f, r, s, m, i, x_pair], Signed k (inv part1, inv part2))])
  fun over_of (s', t') = is (Equal (over (Signed k (#1 s', #1 t')), Signed k (inv (minus (#1 s', #1 t')), inv (minus (#1 t', #1 s')))))
    (on_cuts over_pair [s', t'])
  (* for a cut a: a - 0 = a and 0 - a = 0 *)
  val a' = (a, at_a)
  val zero_below = Q.replace [equation known (Zero ++ A, A)] (adds known (Zero, A)) (Inside (#1 zero', a))
  val minus_zero = cuts ["a"]
    (let val u = minus (a, #1 zero')
         val known = minus_in [zero', a'] :: known
     in follow [equation known (N u, Zero ++ N u), use zero_below (minus_law [zero', a'])] end)
  val zero_minus = cuts ["a"] (follow [use zero_below (minus_empty [a', zero']), empty])
  val over_cut = cuts ["a"] (follow [over_of (a', zero'),
    Q.equal [on_cuts minus_zero [a'], on_cuts zero_minus [a']] (Signed k (inv (minus (a, #1 zero')), inv (minus (#1 zero', a))), Signed k (inv a, inv (#1 zero'))),
    Q.equal [inverse_zero] (Signed k (inv a, inv (#1 zero')), Signed k (inv a, #1 zero'))])
  val zero_term = signed_term (Zero, Zero)
  val one_term = signed_term (One, Zero)
  val over_zero = follow [is (Equal (over zero_term, Signed k (inv (#1 zero'), #1 zero'))) (on_cuts over_cut [zero']),
    Q.equal [inverse_zero] (Signed k (inv (#1 zero'), #1 zero'), zero_term)]
  (* 1 is not 0, because 1 - 0 is the first part of 1 *)
  val one_not_zero =
    let
      val th = from (Equal (one_term, zero_term)) (fn e =>
        let val same = follow [turned (on_cuts minus_zero [one']), turned (part_of_signed plus_part_law plus_sign (#1 one', #1 zero') (minus (#1 one', #1 zero'))),
              Q.equal [e] (Section (one_term, plus_sign), Section (zero_term, plus_sign)),
              part_of_signed plus_part_law plus_sign (#1 zero', #1 zero') (minus (#1 zero', #1 zero')), on_cuts minus_zero [zero'], turned empty]
        in by [one_not_empty, is (Equal (#1 one', EmptyClass)) same] False end)
    in by [th] (Not (Equal (one_term, zero_term))) end

  (* ---- x * (1 / x) = 1 ---- *)
  val [P1, P2, Q1, Q2] = List.map N [part1, part2, inv part1, inv part2]
  val known_parts = [in_part1, in_part2, in_inv1, in_inv2] @ known
  (* (a, b) = (a - b, b - a) *)
  val as_parts = equal_by known_parts ((A, B), (P1, P2)) (follow [turned balance1, equation known_parts (B ++ P1, P1 ++ B)])
  (* one of the parts is 0; u: the other one, e: x and 1 / x with u, 1 / u and 0; single is 1 as a number *)
  val times_over = cuts ["a", "b"] (from (Not (Equal (x_pair, zero_term))) (fn not_zero =>
    let
      val goal = Equal (SignedProduct k (x_pair, over x_pair), one_term)
      val over_here = over_of (a', (b, at_b))
      fun one_part (u, u_in, u_is_empty) (whole, inverse) none =
        let
          (* whole, inverse: the pairs for u and 1 / u. none: the other part and its reciprocal are 0 *)
          val not_empty = from (Equal (u, EmptyClass)) (fn e => by [not_zero, u_is_empty e] False)
          val not_empty = by [not_empty] (Not (Equal (u, EmptyClass)))
          val product = is (Equal (times (u, inv u), #1 one')) (use not_empty (fit u_in (values inverse_product [u])))
          val x_is = follow [as_parts, Q.equal none (signed_term (P1, P2), signed_term whole)]
          val over_is = follow [over_here, Q.equal none (signed_term (Q1, Q2), signed_term inverse)]
        in (x_is, over_is, product) end
      (* the product of the pairs is (u * (1 / u), 0) *)
      fun finish (x_is, over_is, product) (whole, inverse) uu =
        follow [Q.equal [x_is, over_is] (SignedProduct k (x_pair, over x_pair), SignedProduct k (signed_term whole, signed_term inverse)),
          signed_equation known_parts (Mul (V whole, V inverse), V (uu, Zero)), Q.equal [product] (signed_term (uu, Zero), one_term)]
      fun empty_part e none (one, two) =                   (* x = 0, if both parts are 0 *)
        follow [as_parts, Q.equal none (signed_term (P1, P2), signed_term (one, two)), Q.equal [follow [e, empty]] (signed_term (one, two), zero_term)]
      fun zero_parts h (part, reverse) =                   (* a part is 0, and its reciprocal *)
        let val e = follow [use h (minus_empty reverse), empty]
        in [e, follow [Q.equal [e] (inv part, inv (#1 zero')), inverse_zero]] end
      val b' = (b, at_b)
      val first = from (Inside (b, a)) (fn h =>
        let val none = zero_parts h (part2, [a', b']) val (whole, inverse) = ((P1, Zero), (Q1, Zero))
        in is goal (finish (one_part (part1, in_part1, fn e => empty_part e none whole) (whole, inverse) none) (whole, inverse) (P1 ** Q1)) end)
      val second = from (Inside (a, b)) (fn h =>
        let val none = zero_parts h (part1, [b', a']) val (whole, inverse) = ((Zero, P2), (Zero, Q2))
        in is goal (finish (one_part (part2, in_part2, fn e => empty_part e none whole) (whole, inverse) none) (whole, inverse) (P2 ** Q2)) end)
    in by [first, second, compare (a', b')] goal end))

  (* ---- the laws ---- *)
  fun is_signed x = IsSigned k x
  (* a, b: the reciprocal has a sign *)
  val over_signed = cuts ["a", "b"]
    (let
       fun body (s', t') = And (cut s', And (cut t', Equal (over x_pair, Signed k (s', t'))))
       val th = by [in_inv1, in_inv2, over_of (a', (b, at_b))] (body (inv part1, inv part2))
       val th = witness (inv part1, "sign.a", Exists ("sign.b", body (Variable "sign.a", Variable "sign.b")))
         (witness (inv part2, "sign.b", body (inv part1, Variable "sign.b")) th)
     in is (is_signed (over x_pair)) th end)
  val pair_ab = [a', (b, at_b)]
  val has_sign_law = for_signed ["x"] (is_signed (over x)) (fn goal => is goal (on_cuts over_signed pair_ab))
  val one_law = for_signed ["x"] (Implies (Not (Equal (x, zero_term)), Equal (SignedProduct k (x, over x), one_term))) (fn goal => is goal (on_cuts times_over pair_ab))
  (* for x, y, z with y * z = 1: (x * z) * y = x, and x = 0 if x * y = 0 *)
  fun product (s', t') = SignedProduct k (s', t')
  val product_one = Equal (product (y, z), one_term)
  val signed = List.map (is_signed o Variable)
  val back_law = close ["x", "y", "z"]
    (let
       val move = for_signed ["x", "y", "z"] (Equal (product (product (x, z), y), product (x, product (y, z)))) (fn goal => is goal (signed_equation known (Mul (Mul (x', z'), y'), Mul (x', Mul (y', z')))))
       val move' = for_signed ["x", "y", "z"] (Equal (product (x, product (y, z)), product (product (x, y), z))) (fn goal => is goal (signed_equation known (Mul (x', Mul (y', z')), Mul (Mul (x', y'), z'))))
       val unit = for_signed ["x"] (Equal (product (x, one_term), x)) (fn goal => is goal (signed_equation known (Mul (x', V (One, Zero)), x')))
       val none = for_signed ["z"] (Equal (product (zero_term, z), zero_term)) (fn goal => is goal (signed_equation known (Mul (nothing, z'), nothing)))
       val [x_in, y_in, z_in] = List.map assume (signed ["x", "y", "z"])
       val e = assume product_one
       fun three th = use z_in (use y_in (use x_in th))
       val one = follow [three move, Q.equal [e] (product (x, product (y, z)), product (x, one_term)), use x_in unit]
       val two = from (Equal (product (x, y), zero_term)) (fn e' =>
         follow [turned (use x_in unit), Q.equal [e] (product (x, one_term), product (x, product (y, z))), three move',
           Q.equal [e'] (product (product (x, y), z), product (zero_term, z)), use z_in none])
     in given (signed ["x", "y", "z"] @ [product_one]) (by [one, two]
          (And (Equal (product (product (x, z), y), x), Implies (Equal (product (x, y), zero_term), Equal (x, zero_term))))) end)
  val at_over =                                            (* the same with 1 / y for z *)
    let
      val over_y = over y
      val y_in = assume (is_signed y)
      val not_zero = assume (Not (Equal (y, zero_term)))
      fun at_y th p = is p (all_elim y (close ["x"] th))
      val z_in = use y_in (at_y has_sign_law (Implies (is_signed y, is_signed over_y)))
      val e = use not_zero (use y_in (at_y one_law (chain [is_signed y, Not (Equal (y, zero_term))] (Equal (product (y, over_y), one_term)))))
      val whole = And (Equal (product (product (x, over_y), y), x), Implies (Equal (product (x, y), zero_term), Equal (x, zero_term)))
      val th = is (chain [is_signed x, is_signed y, is_signed over_y, Equal (product (y, over_y), one_term)] whole) (values back_law [x, y, over_y])
    in given [is_signed x, is_signed y, Not (Equal (y, zero_term))] (use e (use z_in (use y_in (use (assume (is_signed x)) th)))) end
  val laws = division_laws k
  val general = ListPair.mapEq (fn ((_, p), proof) => close system_names (given (division_premises k) (close division_names (is p (proof p)))))
    (laws, [fn _ => has_sign_law, fn _ => one_law, fn _ => over_zero, fn _ => one_not_zero, fn p => by [at_over] p, fn p => by [at_over] p,
      fn _ => discharge (cut a) (on_cuts over_cut [a'])])
end;

functor Division (structure Before : STAGE03 structure S : STAGE04 where type stage03 = Before.theorem
                  val definitions : Kernel.theorem list) :
sig
  (* every division_names p, for each p of division_laws reals: division of real numbers *)
  val real_numbers : S.theorem list
end =
struct
  structure Subtracted = Subtraction (structure Before = Before structure S = S val definitions = definitions)
  structure Divided = DividedCuts (structure Before = Before structure S = S val definitions = definitions)
  open Subtracted ReciprocalNames SignedNames DivisionNames
  (* ---- two more laws of the fractions ---- *)
  val one_positive = is_positive [] (one, one) (not_after_zero [] Zero)
  val name = #name product
  val product_law = value_law product
  val reciprocals_here = is (reciprocals (Fractions, order, name, fraction (one, one))) (every [x_parts]
    (Implies (positive x, reciprocal_of (Fractions, order, name, fraction (one, one)) x))
    (fn [i1, i2, b_not] => fn _ => from (positive (fraction (A, B))) (fn pos =>
      let
        val known = [i1, i2]
        val (z', xz, unit) = ((B, A), (A ** B, B ** A), (one, one))
        val z_in = is_in known z' (numerator known (A, B) pos)
        fun apply (s, t) = At name (s, t)
        val value = is (Equal (apply (fraction (A, B), fraction z'), fraction xz)) (law product_law (numbers_in known [A, B, B, A]) (List.map t [A, B, B, A]))
        val low = below_by known (xz, unit) Zero (equation known (((A ** B) ** one) ++ Zero, one ** (B ** A)))
        val high = below_by known (unit, xz) Zero (equation known ((one ** (B ** A)) ++ Zero, (A ** B) ** one))
        fun body z = And (In (z, Fractions), And (below (apply (fraction (A, B), z), fraction unit), below (fraction unit, apply (fraction (A, B), z))))
        val th = by [z_in, Q.replace [value] low (below (apply (fraction (A, B), fraction z'), fraction unit)),
          Q.replace [value] high (below (fraction unit, apply (fraction (A, B), fraction z')))] (body (fraction z'))
      in is (reciprocal_of (Fractions, order, name, fraction unit) (fraction (A, B))) (witness (fraction z', "some.z", body (Variable "some.z")) th) end)))
  val more_laws = ListPair.mapEq finished
    ([CutDifferenceNames.positive (Fractions, ByValue) one_fraction, reciprocals (Fractions, ByValue, FractionProduct, one_fraction)], [one_positive, reciprocals_here])

  val real_numbers =
    let
      val {f, r, s, m, n, i} = SignedNames.reals
      val laws = List.map (fn th => values th [f, r, s, m, n, i]) Divided.general
      (* as in signed.ML: the names of bound variables are changed only once *)
      fun renamed (h :: hs, Implies (p, q)) = is p h :: renamed (hs, q) | renamed ([], _) = [] | renamed _ = raise Fail "division: premises"
      val known = renamed (fractions @ product_of_fractions @ [fractions_distribute] @ more_laws, statement (hd laws))
    in ListPair.mapEq (fn ((_, p), th) => is (List.foldr Forall p division_names) (List.foldl (fn (h, th) => modus_ponens h th) th known))
         (division_laws SignedNames.reals, laws) end
end;
