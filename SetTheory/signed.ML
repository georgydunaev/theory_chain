(* theory_chain/SetTheory/signed.ML: cuts with a sign, proved in Stage04. Load after distributive.ML and subtraction.ML. Untrusted:
   each step is made by S.

   f, r, s, m are an ordered class with + and *, as in distributive.ML, n and i are its 0 and 1. A pair of cuts (a, b) stands for
   a - b, which may be negative. Two pairs (a, b) and (c, d) stand for the same number if a + d = c + b. So each number has its own
   class Signed (a, b), made from the cuts a - b and b - a, one of which is empty. With the fractions for f these are all real
   numbers. *)
structure SignedNames =
struct
  local
    open Terms Names RelationNames NumberNames CutNames FractionNames CutOperationNames RealNames CutDifferenceNames DistributiveNames Symbols
    val v = Variable
    fun chain ps q = List.foldr Implies q ps
  in
    (* body (t1, t2, ...) as a class in which each of these terms occurs only once: the w that are in body (x1, x2, ...) for all
       x1 = t1, x2 = t2, ... Without this the terms below double again and again *)
    fun once_class name count body =
      let
        fun new kind = List.tabulate (count, fn j => name ^ "." ^ kind ^ Int.toString j)
        val (outside, inside) = (new "out", new "in")
        val w = name ^ ".w"
      in symbol name outside (Class (w, List.foldr (fn ((x, y), p) => Forall (y, Implies (Equal (v y, v x), p)))
           (In (v w, body (List.map v inside))) (ListPair.zip (outside, inside)))) end
    val (plus_sign, minus_sign) = (zero, after zero)
    (* the class with the parts u and w *)
    fun with_parts [u, w] = Pairs [u, w] (fn (j, x) => Or (And (Equal (j, plus_sign), In (x, u)), And (Equal (j, minus_sign), In (x, w))))
      | with_parts _ = raise Fail "with_parts"
    fun Plus_part x = Section (x, plus_sign)
    fun Minus_part x = Section (x, minus_sign)
    fun signed_body [f, r, s, a, b] = with_parts [Difference (f, r, s) (a, b), Difference (f, r, s) (b, a)]
      | signed_body _ = raise Fail "signed_body"
    val signed = once_class "signed" 5 signed_body
    type system = {f : term, r : term, s : term, m : term, n : term, i : term}
    fun Signed ({f, r, s, ...} : system) (a, b) = signed [f, r, s, a, b]
    fun sum_body [f, r, s, x, y] =
          let val plus = Combined (f, r, s) in signed [f, r, s, plus (Plus_part x, Plus_part y), plus (Minus_part x, Minus_part y)] end
      | sum_body _ = raise Fail "sum_body"
    val signed_sum = once_class "signed_sum" 5 sum_body
    fun product_body [f, r, s, m, x, y] =
          let val (plus, times) = (Combined (f, r, s), Combined (f, r, m))
          in signed [f, r, s, plus (times (Plus_part x, Plus_part y), times (Minus_part x, Minus_part y)),
               plus (times (Plus_part x, Minus_part y), times (Minus_part x, Plus_part y))] end
      | product_body _ = raise Fail "product_body"
    val signed_product = once_class "signed_product" 6 product_body
    fun negative_body [x] = with_parts [Minus_part x, Plus_part x] | negative_body _ = raise Fail "negative_body"
    val negative = once_class "negative" 1 negative_body
    fun SignedSum ({f, r, s, ...} : system) (x, y) = signed_sum [f, r, s, x, y]
    fun SignedProduct ({f, r, s, m, ...} : system) (x, y) = signed_product [f, r, s, m, x, y]
    fun Negative x = negative [x]
    fun Zero_cut ({f, r, n, ...} : system) = Below (f, r) n
    fun One_cut ({f, r, i, ...} : system) = Below (f, r) i
    (* the number with sign of a cut a *)
    fun SignedOf k a = Signed k (a, Zero_cut k)
    fun IsSigned (k as {f, r, ...} : system) x =
      Exists ("sign.a", Exists ("sign.b", And (Cut (f, r) (v "sign.a"), And (Cut (f, r) (v "sign.b"), Equal (x, Signed k (v "sign.a", v "sign.b"))))))
    fun AtMostSigned ({f, r, s, ...} : system) (x, y) =
      let val plus = Combined (f, r, s) in Inside (plus (Plus_part x, Minus_part y), plus (Plus_part y, Minus_part x)) end

    fun signed_premises ({f, r, s, m, n, i} : system) =
      difference_premises (f, r, s, n) @ operation_laws (f, r, m) @ [neutral (f, r, m) i, distributes (f, r, s, m)]
    (* the theorems, for all x, y, z, a, b *)
    val signed_names = ["x", "y", "z", "a", "b"]
    fun signed_laws (k as {f, r, s, m, ...} : system) =
      let
        val [x, y, z, a, b] = List.map v signed_names
        val (is, sum, product, le, of_cut) = (IsSigned k, SignedSum k, SignedProduct k, AtMostSigned k, SignedOf k)
        val (cut, zero, one) = (Cut (f, r), of_cut (Zero_cut k), of_cut (One_cut k))
        fun both p = chain [is x, is y] p
        fun three p = chain [is x, is y, is z] p
      in
        [("the sum has a sign", both (is (sum (x, y)))),
         ("the product has a sign", both (is (product (x, y)))),
         ("the negative has a sign", Implies (is x, is (Negative x))),
         ("0 has a sign", is zero),
         ("1 has a sign", is one),
         ("x + y = y + x", both (Equal (sum (x, y), sum (y, x)))),
         ("(x + y) + z = x + (y + z)", three (Equal (sum (sum (x, y), z), sum (x, sum (y, z))))),
         ("x + 0 = x", Implies (is x, Equal (sum (x, zero), x))),
         ("x + (-x) = 0", Implies (is x, Equal (sum (x, Negative x), zero))),
         ("x * y = y * x", both (Equal (product (x, y), product (y, x)))),
         ("(x * y) * z = x * (y * z)", three (Equal (product (product (x, y), z), product (x, product (y, z))))),
         ("x * 1 = x", Implies (is x, Equal (product (x, one), x))),
         ("x * (y + z) = x * y + x * z", three (Equal (product (x, sum (y, z)), sum (product (x, y), product (x, z))))),
         ("x <= y or y <= x", both (Or (le (x, y), le (y, x)))),
         ("x <= y and y <= z give x <= z", three (chain [le (x, y), le (y, z)] (le (x, z)))),
         ("x <= y and y <= x give x = y", both (chain [le (x, y), le (y, x)] (Equal (x, y)))),
         ("x <= y gives x + z <= y + z", three (Implies (le (x, y), le (sum (x, z), sum (y, z))))),
         ("0 <= x and 0 <= y give 0 <= x * y", both (chain [le (zero, x), le (zero, y)] (le (zero, product (x, y))))),
         ("the sum of cuts", chain [cut a, cut b] (Equal (sum (of_cut a, of_cut b), of_cut (Combined (f, r, s) (a, b))))),
         ("the product of cuts", chain [cut a, cut b] (Equal (product (of_cut a, of_cut b), of_cut (Combined (f, r, m) (a, b))))),
         ("the order of cuts", chain [cut a, cut b] (Iff (le (of_cut a, of_cut b), Inside (a, b))))]
      end
    val system_names = ["f", "r", "s", "m", "n", "i"]
    val variables : system = {f = v "f", r = v "r", s = v "s", m = v "m", n = v "n", i = v "i"}
    val reals : system = {f = Fractions, r = ByValue, s = FractionSum, m = FractionProduct, n = zero_fraction, i = one_fraction}
  end
end;

(* general: every system_names (chain (signed_premises variables) (every signed_names p)), for each p of signed_laws variables.
   The other steps are also used in division.ML *)
functor SignedCuts (structure Before : STAGE03 structure S : STAGE04 where type stage03 = Before.theorem
                    val definitions : Kernel.theorem list) =
struct
  structure X = Relations (structure Before = Before structure S = S val definitions = definitions)
  structure M = Numbers (structure Before = Before structure S = S val definitions = definitions)
  structure CutLaws = Cuts (structure Before = Before structure S = S val definitions = definitions)
  structure Operations = CutOperations (structure Before = Before structure S = S val definitions = definitions)
  structure Differences = CutDifferences (structure Before = Before structure S = S val definitions = definitions)
  structure Distribution = DistributiveCuts (structure Before = Before structure S = S val definitions = definitions)
  open Terms S X.Tools.Rules X.Tools Names RelationNames CutNames CutOperationNames CutDifferenceNames DistributiveNames SignedNames
  val [f, r, s, m, n, i, a, b, c, d, e, g, x, y, z, u, w] =
    List.map Variable ["f", "r", "s", "m", "n", "i", "a", "b", "c", "d", "e", "g", "x", "y", "z", "u", "w"]
  val turned = Q.symmetric
  fun is p th = Q.replace [] th p
  fun from p proof = discharge p (proof (assume p))
  (* as use, but h may have other names for bound variables than the premise of th *)
  fun fit h th = case statement th of
      Implies (p, _) => modus_ponens (if statement h = p then h else is p h) th | _ => raise Fail "fit"
  val use = fit
  (* equations one after the other; two terms in the middle may have different names for bound variables *)
  fun follow (th :: ths) = List.foldl (fn (next, th) => case (statement th, statement next) of
        (Defined ("=", [_, t]), Defined ("=", [t', t''])) => Q.transitive th (if t = t' then next else is (Equal (t, t'')) next)
      | _ => raise Fail "follow") th ths
    | follow [] = raise Fail "follow"

  (* ---- once_class ---- *)
  (* for variables: (the class = body) *)
  fun open_once name count make body =
    let
      val xs = List.tabulate (count, fn j => "x" ^ Int.toString j)
      val ys = List.tabulate (count, fn j => "y" ^ Int.toString j)
      val (class, whole) = (make (List.map Variable xs), body (List.map Variable xs))
      val w = Variable "w"
      val all = List.foldr (fn ((x, y), p) => Forall (y, Implies (Equal (Variable y, Variable x), p)))
        (In (w, body (List.map Variable ys))) (ListPair.zip (xs, ys))
      val law = is (Iff (In (w, class), And (Set w, all))) (N.member (w, class))
      val there = from all (fn h => is (In (w, whole)) (List.foldl (fn (x, th) => use (Q.reflexive (Variable x)) (all_elim (Variable x) th)) h xs))
      val back = from (In (w, whole)) (fn h =>
        let
          val equals = ListPair.map (fn (x, y) => assume (Equal (Variable y, Variable x))) (xs, ys)
          val th = Q.replace equals h (In (w, body (List.map Variable ys)))
        in List.foldr (fn ((x, y), th) => generalisation y (discharge (Equal (Variable y, Variable x)) th)) th (ListPair.zip (xs, ys)) end)
      val set = from (In (w, whole)) N.element_is_set
    in close xs (is (Equal (class, whole)) (Q.from_elements (generalisation "w" (by [law, there, back, set] (Iff (In (w, class), In (w, whole))))))) end
  val k = variables
  val signed_opens = open_once "signed" 5 (fn [f, r, s, a, b] => Signed {f = f, r = r, s = s, m = m, n = n, i = i} (a, b) | _ => raise Fail "") signed_body
  val sum_opens = open_once "signed_sum" 5 (fn [f, r, s, x, y] => SignedSum {f = f, r = r, s = s, m = m, n = n, i = i} (x, y) | _ => raise Fail "") sum_body
  val product_opens = open_once "signed_product" 6
    (fn [f, r, s, m, x, y] => SignedProduct {f = f, r = r, s = s, m = m, n = n, i = i} (x, y) | _ => raise Fail "") product_body
  val negative_opens = open_once "negative" 1 (fn [x] => Negative x | _ => raise Fail "") negative_body

  (* ---- the parts ---- *)
  val zero_set = N.element_is_set M.zero_is_number
  val one_set = N.element_is_set (use M.zero_is_number (all_elim plus_sign M.after_is_number))
  val signs_differ = is (Not (Equal (plus_sign, minus_sign)))
    (by [is (Not (Equal (minus_sign, plus_sign))) (use M.zero_is_number (all_elim plus_sign M.after_is_not_zero)),
         from (Equal (plus_sign, minus_sign)) turned] (Not (Equal (plus_sign, minus_sign))))
  (* u, w: (the parts of with_parts [u, w] are u and w) *)
  val (plus_part_law, minus_part_law) =
    let
      fun p (j, x) = Or (And (Equal (j, plus_sign), In (x, u)), And (Equal (j, minus_sign), In (x, w)))
      val whole = with_parts [u, w]
      val pairs = X.in_pairs [u, w] p
      fun law sign sign_set part =
        let
          val section = is (Iff (In (x, Section (whole, sign)), And (Set x, In (Ordered (sign, x), whole)))) (N.member (x, Section (whole, sign)))
          val inside = at [sign, x] pairs (chain [Set sign, Set x] (Iff (In (Ordered (sign, x), whole), p (sign, x))))
          val not_equal = from (Equal (minus_sign, plus_sign)) turned
        in close ["u", "w"] (is (Equal (Section (whole, sign), part)) (Q.from_elements (generalisation "x"
             (by [section, inside, is (Set sign) sign_set, from (In (x, part)) N.element_is_set, Q.reflexive sign, signs_differ, not_equal]
                (Iff (In (x, Section (whole, sign)), In (x, part))))))) end
    in (law plus_sign zero_set u, law minus_sign one_set w) end

  (* ---- the laws for cuts, for the variables f, r, s, m, n, i ---- *)
  val premises = List.map assume (signed_premises k)
  fun find p = case List.find (fn th => statement th = p) premises of SOME th => th | NONE => raise Fail "signed: an unknown premise"
  fun with_premises ps th = List.foldl (fn (p, th) => fit (find p) th) th ps
  fun cut t = Cut (f, r) t
  (* An element is (t, the theorem that t is a cut). A law is a function from a list of elements *)
  fun law names th =
    let val closed = close names th
    in fn ts => List.foldl (fn ((_, t_in), th) => fit t_in th) (values closed (List.map #1 ts)) ts end
  fun operation_law o' j terms = with_premises (operation_laws (f, r, o'))
    (values (List.nth (Operations.combined, j)) ([f, r, o', a, b, c] @ terms))
  val sums = List.tabulate (6, fn j => operation_law s j [n, y])
  val products = List.tabulate (6, fn j => operation_law m j [i, y])
  fun plus (t, t') = Combined (f, r, s) (t, t')
  fun times (t, t') = Combined (f, r, m) (t, t')
  fun minus (t, t') = Difference (f, r, s) (t, t')
  val (ab, abc) = (["a", "b"], ["a", "b", "c"])
  val [known_a, known_b, known_c] = List.map (assume o cut) [a, b, c]
  (* the same law, with the names of bound variables as in f *)
  fun shaped f th ts = is (f (List.map #1 ts)) (th ts)
  fun equal_shape f = shaped (fn ts => Equal (f ts))
  fun commutes o' = equal_shape (fn [a, b] => (o' (a, b), o' (b, a)) | _ => raise Fail "commutes")
  fun associates o' = equal_shape (fn [a, b, c] => (o' (o' (a, b), c), o' (a, o' (b, c))) | _ => raise Fail "associates")
  fun gives_cut o' = shaped (fn [a, b] => cut (o' (a, b)) | _ => raise Fail "gives_cut")
  fun neutral_law ths j unit = law ["a"] (discharge (cut a) (fit (find (neutral (f, r, #1 unit) (#2 unit))) (fit known_a (List.nth (ths, j)))))
  val pn = gives_cut plus (law ab (hd sums))
  val p_commute = commutes plus (law ab (List.nth (sums, 1)))
  val p_associate = associates plus (law abc (List.nth (sums, 2)))
  val p0 = equal_shape (fn ts => (plus (hd ts, Zero_cut k), hd ts)) (neutral_law sums 4 (s, n))
  val tn = gives_cut times (law ab (hd products))
  val t_commute = commutes times (law ab (List.nth (products, 1)))
  val t_associate = associates times (law abc (List.nth (products, 2)))
  val times_one = equal_shape (fn ts => (times (hd ts, One_cut k), hd ts)) (neutral_law products 4 (m, i))
  val monotone_sum = close abc (List.nth (sums, 3))
  val distribute = equal_shape (fn [a, b, c] => (times (a, plus (b, c)), plus (times (a, b), times (a, c))) | _ => raise Fail "distribute") (law abc (given [cut a, cut b, cut c]
    (List.foldl (fn (p, th) => fit (find p) th) (values Distribution.general [f, r, s, m, a, b, c]) (DistributiveNames.premises (f, r, s, m)))))
  val differences = List.map (fn th => with_premises (difference_premises (f, r, s, n)) (values th [f, r, s, n, a, b, c])) Differences.differences
  val [minus_in, minus_law, minus_empty, _, cancel_law] = ListPair.map (fn ((names, f), th) => shaped f (law names th))
    ([(ab, fn [a, b] => cut (minus (b, a)) | _ => raise Fail "minus"),
      (ab, fn [a, b] => Implies (Inside (a, b), Equal (plus (a, minus (b, a)), b)) | _ => raise Fail "minus"),
      (ab, fn [a, b] => Implies (Inside (b, a), Equal (minus (b, a), EmptyClass)) | _ => raise Fail "minus"),
      (ab, fn _ => False),
      (abc, fn [a, b, c] => Implies (Equal (plus (a, c), plus (b, c)), Equal (a, b)) | _ => raise Fail "minus")], differences)
  val cancel_inside = shaped (fn [a, b, c] => Implies (Inside (plus (a, c), plus (b, c)), Inside (a, b)) | _ => raise Fail "cancel_inside")
    (law abc (List.nth (differences, 3)))
  val order_laws = [compared (f, r), CutNames.transitive (f, r), dense (f, r)]
  val zero_is = and_left (find (neutral (f, r, s) n))
  val one_is = and_left (find (neutral (f, r, m) i))
  fun cut_of (t, t_in) = (Below (f, r) t, is (cut (Below (f, r) t))
    (fit t_in (with_premises order_laws (values (List.nth (CutLaws.cuts, 4)) [f, r, a, b, Variable "h", Variable "k", x, t]))))
  val (zero', one') = (cut_of (n, zero_is), cut_of (i, one_is))
  fun compare (s', t') = is (Or (Inside (#1 s', #1 t'), Inside (#1 t', #1 s'))) (fit (#2 t') (fit (#2 s') (with_premises [compared (f, r)]
    (values (List.nth (CutLaws.cuts, 3)) [f, r, #1 s', #1 t', Variable "h", Variable "k", x, y]))))
  (* the cut of n is empty *)
  val empty =
    let
      val low = Below (f, r) n
      val at_z = is (Iff (In (z, low), And (Set z, And (In (z, f), CutNames.less r (z, n))))) (N.member (z, low))
      val least_n = from (In (z, f)) (fn h => is (CutNames.le r (n, z)) (use h (all_elim z (find (least (f, r) n)))))
      val none = is (Iff (In (z, EmptyClass), And (Set z, False))) (N.member (z, EmptyClass))
    in Q.from_elements (generalisation "z" (by [at_z, least_n, none] (Iff (In (z, EmptyClass), In (z, low))))) end
  (* x * 0 = 0: x * 0 + x * 0 = x * (0 + 0) = x * 0 = 0 + x * 0 *)
  val t0 = law ["a"] (discharge (cut a)
    (let
       val a' = (a, known_a)
       val a0 = (times (a, #1 zero'), tn [a', zero'])
       val sum = follow [turned (distribute [a', zero', zero']), Q.equal [p0 [zero']] (times (a, plus (#1 zero', #1 zero')), times (a, #1 zero')),
         turned (p0 [a0]), p_commute [a0, zero']]
     in use sum (cancel_law [a0, zero', a0]) end))
  structure E = SumLaws (structure Before = Before structure S = S val definitions = definitions
    val element = cut val plus = plus val times = times val zero' = zero' val one' = one' val after = fn t => plus (t, #1 one')
    val after_in = fn ts => pn [hd ts, one'] val after_is_sum = fn ts => Q.reflexive (plus (#1 (hd ts), #1 one'))
    val pn = pn val p0 = p0 val p_commute = p_commute val p_associate = p_associate val tn = tn
    val t0 = t0 val times_one = times_one val t_commute = t_commute val t_associate = t_associate val distribute = distribute)
  open E
  val t = term_of
  fun cut_in known e = (t e, number_in known e)
  (* s is inside s + u; and from (s is inside t): s + u is inside t + u; and the reverse *)
  fun more (s', t') th u' = is (Inside (plus (s', u'), plus (t', u'))) (use (is (Inside (s', t')) th) (is (Implies (Inside (s', t'), Inside (plus (s', u'), plus (t', u'))))
    (values monotone_sum [s', t', u'])))
  fun adds known (e, e') =
    let
      val start = is (Inside (#1 zero', t e')) (close ["x"] (Q.replace [empty]
        (by [is (Iff (In (x, EmptyClass), And (Set x, False))) (N.member (x, EmptyClass))] (Implies (In (x, EmptyClass), In (x, t e'))))
        (Implies (In (x, #1 zero'), In (x, t e')))))
      val th = more (#1 zero', t e') start (t e)
    in Q.replace [equation known (Zero ++ e, e), equation known (e' ++ e, e ++ e')] th (Inside (t e, t (e ++ e'))) end
  fun cancel known (e, e', e'') sum = use sum (cancel_law (List.map (cut_in known) [e, e', e'']))

  (* ---- when two pairs stand for the same number ---- *)
  val [A, B, C, D, EE, G] = List.map N [a, b, c, d, e, g]
  val [at_a, at_b, at_c, at_d, at_e, at_g] = List.map (assume o cut) [a, b, c, d, e, g]
  fun cuts xs th = List.foldr (fn (x, th) => generalisation x (discharge (cut (Variable x)) th)) th xs
  fun on_cuts th ts = List.foldl (fn ((_, t_in), th) => fit t_in th) (values th (List.map #1 ts)) ts
  val four = ["a", "b", "c", "d"]
  val same_number = Equal (plus (a, d), plus (c, b))
  fun same_parts (a, b, c, d) = And (Equal (minus (a, b), minus (c, d)), Equal (minus (b, a), minus (d, c)))
  val half =                                               (* the case that b is inside a *)
    cuts four (from same_number (fn same => from (Inside (b, a)) (fn b_in_a =>
      let
        val u = minus (a, b)
        val known = [at_a, at_b, at_c, at_d, minus_in [(b, at_b), (a, at_a)]]
        val U = N u
        val a_is = use b_in_a (minus_law [(b, at_b), (a, at_a)])                           (* b + u = a *)
        val sum = follow [equation known ((U ++ D) ++ B, (B ++ U) ++ D), Q.equal [a_is] (t ((B ++ U) ++ D), t (A ++ D)), same]
        val c_is = cancel known (U ++ D, C, B) sum                                         (* u + d = c *)
        val d_in_c = Q.replace [equation known (D ++ U, U ++ D)] (adds known (D, U)) (Inside (t D, t (U ++ D)))
        val d_in_c = Q.replace [c_is] d_in_c (Inside (d, c))
        val known = minus_in [(d, at_d), (c, at_c)] :: known
        val W = N (minus (c, d))
        val c_is' = use d_in_c (minus_law [(d, at_d), (c, at_c)])                          (* d + (c - d) = c *)
        val u_is = cancel known (U, W, D) (follow [c_is, turned c_is', equation known (D ++ W, W ++ D)])
        val none = follow [use b_in_a (minus_empty [(a, at_a), (b, at_b)]), turned (use d_in_c (minus_empty [(c, at_c), (d, at_d)]))]
      in and_intro u_is none end)))
  val parts_equal = cuts four (from same_number (fn same =>
    let
      val known = [at_a, at_b, at_c, at_d]
      val one = use same (on_cuts half [(a, at_a), (b, at_b), (c, at_c), (d, at_d)])
      val sum = follow [equation known (B ++ C, C ++ B), turned same, equation known (A ++ D, D ++ A)]
      val two = use sum (on_cuts half [(b, at_b), (a, at_a), (d, at_d), (c, at_c)])
    in by [one, two, compare ((a, at_a), (b, at_b))] (same_parts (a, b, c, d)) end))
  fun signed_term (e, e') = Signed k (t e, t e')
  (* the pairs of expressions x, y stand for the same number, by a proof of (a + d = c + b): (Signed x = Signed y) *)
  fun open_signed (s', t') = values signed_opens [f, r, s, s', t']
  val signed_equal = cuts four (from same_number (fn same =>
    let val th = use same (on_cuts parts_equal [(a, at_a), (b, at_b), (c, at_c), (d, at_d)])
    in follow [is (Equal (Signed k (a, b), signed_body [f, r, s, a, b])) (open_signed (a, b)),
         Q.equal [and_left th, and_right th] (signed_body [f, r, s, a, b], signed_body [f, r, s, c, d]),
         turned (is (Equal (Signed k (c, d), signed_body [f, r, s, c, d])) (open_signed (c, d)))] end))
  fun equal_by known ((a, b), (c, d)) same = use same (on_cuts signed_equal (List.map (cut_in known) [a, b, c, d]))
  (* the same if this is an equation between sums *)
  fun equal_signed known ((a, b), (c, d)) = equal_by known ((a, b), (c, d)) (equation known (a ++ d, c ++ b))

  (* ---- the operations, for pairs ---- *)
  (* a, b: the parts of Signed (a, b) are a - b and b - a *)
  fun part_of_signed parts sign (s', t') whole =
    follow [Q.equal [is (Equal (Signed k (s', t'), signed_body [f, r, s, s', t'])) (open_signed (s', t'))]
        (Section (Signed k (s', t'), sign), Section (signed_body [f, r, s, s', t'], sign)),
      is (Equal (Section (signed_body [f, r, s, s', t'], sign), whole)) (values parts [minus (s', t'), minus (t', s')])]
  fun plus_part (s', t') = part_of_signed plus_part_law plus_sign (s', t') (minus (s', t'))
  fun minus_part (s', t') = part_of_signed minus_part_law minus_sign (s', t') (minus (t', s'))
  (* a, b: b + (a - b) = a + (b - a) *)
  val balance = cuts ["a", "b"]
    (let
       val (u, w) = (minus (a, b), minus (b, a))
       fun one (s', t') =                                  (* if s is inside t: s + (t - s) = t = t + (s - t) *)
         from (Inside (#1 s', #1 t')) (fn h => follow [use h (minus_law [s', t']),
           turned (follow [Q.equal [follow [use h (minus_empty [t', s']), empty]] (plus (#1 t', minus (#1 s', #1 t')), plus (#1 t', #1 zero')), p0 [t']])])
       val (a', b') = ((a, at_a), (b, at_b))
       val goal = Equal (plus (b, u), plus (a, w))
     in by [compare (a', b'), one (b', a'), from (Inside (a, b)) (fn h => turned (use h (one (a', b'))))] goal end)
  (* for a pair (a, b): the expressions for a - b and b - a, the theorems that they are cuts, and b + (a - b) = a + (b - a) *)
  fun parts_of (s', t') =
    ((N (minus (#1 s', #1 t')), N (minus (#1 t', #1 s'))), [minus_in [(#1 t', #2 t'), (#1 s', #2 s')], minus_in [(#1 s', #2 s'), (#1 t', #2 t')]],
     on_cuts balance [s', t'])
  val known4 = [at_a, at_b, at_c, at_d]
  val (pair1, pair2) = ((A, B), (C, D))
  val ((P, P'), in1, balance1) = parts_of ((a, at_a), (b, at_b))
  val ((R, R'), in2, balance2) = parts_of ((c, at_c), (d, at_d))
  val known8 = known4 @ in1 @ in2
  (* (a, b) = (a - b, b - a) *)
  val as_parts = equal_by known8 (pair1, (P, P')) (follow [turned balance1, equation known8 (B ++ P, P ++ B)])
  val (first, second) = (Signed k (a, b), Signed k (c, d))
  val parts_here = [plus_part (a, b), minus_part (a, b), plus_part (c, d), minus_part (c, d)]
  val sum_of_pairs = cuts four
    (let
       val (above, below) = (P ++ R, P' ++ R')
       val opened = is (Equal (SignedSum k (first, second), sum_body [f, r, s, first, second])) (values sum_opens [f, r, s, first, second])
       val same = follow [equation known8 ((P ++ R) ++ (B ++ D), (B ++ P) ++ (D ++ R)),
         Q.equal [balance1, balance2] (t ((B ++ P) ++ (D ++ R)), t ((A ++ P') ++ (C ++ R'))),
         equation known8 ((A ++ P') ++ (C ++ R'), (A ++ C) ++ (P' ++ R'))]
     in follow [opened, Q.equal parts_here (sum_body [f, r, s, first, second], signed_term (above, below)),
          equal_by known8 ((above, below), (A ++ C, B ++ D)) same] end)
  val product_of_pairs = cuts four
    (let
       fun result ((a, b), (c, d)) = (a ** c ++ b ** d, a ** d ++ b ** c)
       val opened = is (Equal (SignedProduct k (first, second), product_body [f, r, s, m, first, second])) (values product_opens [f, r, s, m, first, second])
       val one = result ((P, P'), (R, R'))
       val two = result ((A, B), (R, R'))
       val three = result ((A, B), (C, D))
       val same = follow [equation known8 (#1 one ++ #2 two, (B ++ P) ** R ++ (A ++ P') ** R'),
         Q.equal [balance1] (t ((B ++ P) ** R ++ (A ++ P') ** R'), t ((A ++ P') ** R ++ (B ++ P) ** R')),
         equation known8 ((A ++ P') ** R ++ (B ++ P) ** R', #1 two ++ #2 one)]
       val same' = follow [equation known8 (#1 two ++ #2 three, A ** (D ++ R) ++ B ** (C ++ R')),
         Q.equal [balance2] (t (A ** (D ++ R) ++ B ** (C ++ R')), t (A ** (C ++ R') ++ B ** (D ++ R))),
         equation known8 (A ** (C ++ R') ++ B ** (D ++ R), #1 three ++ #2 two)]
     in follow [opened, Q.equal parts_here (product_body [f, r, s, m, first, second], signed_term one),
          equal_by known8 (one, two) same, equal_by known8 (two, three) same'] end)
  val negative_of_pair = cuts ["a", "b"]
    (follow [is (Equal (Negative first, negative_body [first])) (values negative_opens [first]),
       Q.equal parts_here (negative_body [first], signed_body [f, r, s, b, a]),
       turned (is (Equal (Signed k (b, a), signed_body [f, r, s, b, a])) (open_signed (b, a)))])
  (* (Signed (a, b) is at most Signed (c, d)) iff (a + d is inside c + b) *)
  fun le (x, y) = AtMostSigned k (x, y)
  val order_of_pairs = cuts four
    (let
       val (left, right) = (P ++ R', R ++ P')
       val (left', right') = (A ++ D, C ++ B)
       val (more1, more2) = (B ++ D, P' ++ R')
       val sum = follow [equation known8 (left ++ more1, (B ++ P) ++ (R' ++ D)), Q.equal [balance1] (t ((B ++ P) ++ (R' ++ D)), t ((A ++ P') ++ (R' ++ D))),
         equation known8 ((A ++ P') ++ (R' ++ D), left' ++ more2)]
       val sum' = follow [equation known8 (right ++ more1, (D ++ R) ++ (P' ++ B)), Q.equal [balance2] (t ((D ++ R) ++ (P' ++ B)), t ((C ++ R') ++ (P' ++ B))),
         equation known8 ((C ++ R') ++ (P' ++ B), right' ++ more2)]
       fun step (l, l', u, l2, l2', u2) equals h =         (* l inside l' gives l + u inside l' + u, which is l2 + u2 inside l2' + u2 *)
         use (Q.replace equals (more (t l, t l') h (t u)) (Inside (t (l2 ++ u2), t (l2' ++ u2))))
           (cancel_inside (List.map (cut_in known8) [l2, l2', u2]))
       val there = from (Inside (t left, t right)) (step (left, right, more1, left', right', more2) [sum, sum'])
       val back = from (Inside (t left', t right')) (step (left', right', more2, left, right, more1) [sum, sum'])
       val law = by [there, back] (Iff (Inside (t left, t right), Inside (t left', t right')))
     in Q.replace (List.map turned parts_here) law (Iff (le (first, second), Inside (t left', t right'))) end)

  (* ---- the laws ---- *)
  datatype signed = V of expression * expression | Add of signed * signed | Mul of signed * signed | Neg of signed
  fun signed_to_term e = case e of
      V pair => signed_term pair | Add (e, e') => SignedSum k (signed_to_term e, signed_to_term e')
    | Mul (e, e') => SignedProduct k (signed_to_term e, signed_to_term e') | Neg e => Negative (signed_to_term e)
  (* the pair of such a number, and the equation *)
  fun pair_of known e =
    let
      fun two law make (e, e') result =
        let
          val ((p, th), (p', th')) = (pair_of known e, pair_of known e')
        in (result (p, p'), follow [Q.equal [th, th'] (make (signed_to_term e, signed_to_term e'), make (signed_term p, signed_term p')),
             on_cuts law (List.map (cut_in known) [#1 p, #2 p, #1 p', #2 p'])]) end
    in case e of
         V pair => (pair, Q.reflexive (signed_term pair))
       | Add es => two sum_of_pairs (SignedSum k) es (fn ((a, b), (c, d)) => (a ++ c, b ++ d))
       | Mul es => two product_of_pairs (SignedProduct k) es (fn ((a, b), (c, d)) => (a ** c ++ b ** d, a ** d ++ b ** c))
       | Neg e => let val ((a, b), th) = pair_of known e
                  in ((b, a), follow [Q.equal [th] (Negative (signed_to_term e), Negative (signed_term (a, b))),
                       on_cuts negative_of_pair (List.map (cut_in known) [a, b])]) end end
  fun signed_equation known (e, e') =
    let val ((p, th), (p', th')) = (pair_of known e, pair_of known e') in follow [th, equal_signed known (p, p'), turned th'] end
  (* (e is at most e') iff (the sum on the left is inside the one on the right) *)
  fun signed_order known (e, e') =
    let
      val ((p as (a, b), th), (p' as (c, d), th')) = (pair_of known e, pair_of known e')
      val law = on_cuts order_of_pairs (List.map (cut_in known) [a, b, c, d])
      val whole = Iff (le (signed_to_term e, signed_to_term e'), Inside (t (a ++ d), t (c ++ b)))
    in Q.replace [turned th, turned th'] (is (Iff (le (signed_term p, signed_term p'), Inside (t (a ++ d), t (c ++ b)))) law) whole end
  fun has_sign known e =
    let
      val ((a, b), th) = pair_of known e
      val whole = signed_to_term e
      fun body (s', t') = And (cut s', And (cut t', Equal (whole, Signed k (s', t'))))
      val at_ab = by [number_in known a, number_in known b, th] (body (t a, t b))
      val th = witness (t a, "sign.a", Exists ("sign.b", body (Variable "sign.a", Variable "sign.b"))) (witness (t b, "sign.b", body (t a, Variable "sign.b")) at_ab)
    in is (IsSigned k whole) th end

  (* a goal for numbers x, y, z with signs, from a proof for pairs of cuts *)
  val pairs = [("x", (a, b)), ("y", (c, d)), ("z", (e, g))]
  fun name (Variable x) = x | name _ = raise Fail "name"
  fun for_signed xs goal proof =
    let
      fun one [] goal = proof goal
        | one ((x, (s', t')) :: rest) goal =
            let
              val pair = Signed k (s', t')
              val body = And (cut s', And (cut t', Equal (Variable x, pair)))
              val some = is (Exists (name s', Exists (name t', body))) (assume (IsSigned k (Variable x)))
            in take (name s') some (fn h => take (name t') h (fn h =>
                 let
                   val th = one rest (substitute (pair, x, goal))
                   val th = use (by [h] (cut s')) (discharge (cut s') (use (by [h] (cut t')) (discharge (cut t') th)))
                 in Q.replace [turned (by [h] (Equal (Variable x, pair)))] th goal end)) end
      val used = List.filter (fn (x, _) => List.exists (fn y => x = y) xs) pairs
    in given (List.map (fn (x, _) => IsSigned k (Variable x)) used) (one used goal) end
  val known6 = [at_a, at_b, at_c, at_d, at_e, at_g]
  val [x', y', z'] = [V (A, B), V (C, D), V (EE, G)]
  val nothing = V (Zero, Zero)
  val single = V (One, Zero)
  val known = known6
  fun equal_law e goal = is goal (signed_equation known e)
  fun sign_law e goal = is goal (has_sign known e)
  fun through (s1, s2, s3) one two = close ["x"] (by [all_elim x (is (Forall ("x", Implies (In (x, s1), In (x, s2)))) one),
    all_elim x (is (Forall ("x", Implies (In (x, s2), In (x, s3)))) two)] (Implies (In (x, s1), In (x, s3))))
  fun total_law goal =
    by [signed_order known (x', y'), signed_order known (y', x'), compare (cut_in known (A ++ D), cut_in known (C ++ B))] goal
  fun transitive_law goal =
    let
      val (one, two, three) = (signed_order known (x', y'), signed_order known (y', z'), signed_order known (x', z'))
      val th = given [Inside (t (A ++ D), t (C ++ B)), Inside (t (C ++ G), t (EE ++ D))]
        (let
           val first = Q.replace [equation known ((A ++ D) ++ G, (A ++ G) ++ D)] (more (t (A ++ D), t (C ++ B)) (assume (Inside (t (A ++ D), t (C ++ B)))) g)
             (Inside (t ((A ++ G) ++ D), t ((C ++ B) ++ G)))
           val second = Q.replace [equation known ((C ++ G) ++ B, (C ++ B) ++ G), equation known ((EE ++ D) ++ B, (EE ++ B) ++ D)]
             (more (t (C ++ G), t (EE ++ D)) (assume (Inside (t (C ++ G), t (EE ++ D)))) b) (Inside (t ((C ++ B) ++ G), t ((EE ++ B) ++ D)))
           val both = is (Inside (t ((A ++ G) ++ D), t ((EE ++ B) ++ D))) (through (t ((A ++ G) ++ D), t ((C ++ B) ++ G), t ((EE ++ B) ++ D)) first second)
         in use both (cancel_inside (List.map (cut_in known) [A ++ G, EE ++ B, D])) end)
    in by [one, two, three, th] goal end
  fun antisymmetric_law goal =
    let
      val (left, right) = (t (A ++ D), t (C ++ B))
      fun at_x (l, r) = all_elim x (is (Forall ("x", Implies (In (x, l), In (x, r)))) (assume (Inside (l, r))))
      val same = Q.from_elements (generalisation "x" (by [at_x (left, right), at_x (right, left)] (Iff (In (x, left), In (x, right)))))
      val th = given [Inside (left, right), Inside (right, left)] (equal_by known ((A, B), (C, D)) same)
    in by [signed_order known (x', y'), signed_order known (y', x'), th] goal end
  fun keeps_sum_law goal =
    let
      val (one, two) = (signed_order known (x', y'), signed_order known (Add (x', z'), Add (y', z')))
      val (left, right) = (t (A ++ D), t (C ++ B))
      val th = from (Inside (left, right)) (fn h =>
        Q.replace [equation known ((A ++ D) ++ (EE ++ G), (A ++ EE) ++ (D ++ G)), equation known ((C ++ B) ++ (EE ++ G), (C ++ EE) ++ (B ++ G))]
          (more (left, right) h (t (EE ++ G))) (Inside (t ((A ++ EE) ++ (D ++ G)), t ((C ++ EE) ++ (B ++ G)))))
    in by [one, two, th] goal end
  fun keeps_product_law goal =
    let
      val (one, two, three) = (signed_order known (nothing, x'), signed_order known (nothing, y'), signed_order known (nothing, Mul (x', y')))
      val (b_in_a, d_in_c) = (Inside (t (Zero ++ B), t (A ++ Zero)), Inside (t (Zero ++ D), t (C ++ Zero)))
      fun shorter (e, e') p = Q.replace [equation known (Zero ++ e', e'), equation known (e ++ Zero, e)] (assume p) (Inside (t e', t e))
      val th = given [b_in_a, d_in_c]
        (let
           val (u, w) = (minus (a, b), minus (c, d))
           val a_is = use (shorter (A, B) b_in_a) (minus_law [(b, at_b), (a, at_a)])                          (* b + u = a *)
           val c_is = use (shorter (C, D) d_in_c) (minus_law [(d, at_d), (c, at_c)])                          (* d + w = c *)
           val known = minus_in [(b, at_b), (a, at_a)] :: minus_in [(d, at_d), (c, at_c)] :: known
           val (AA, CC) = (B ++ N u, D ++ N w)
           val small = AA ** D ++ B ** CC
           val whole = (AA ** CC ++ B ** D) ++ Zero
           val th = Q.replace [equation known (small ++ N u ** N w, whole), equation known (small, Zero ++ small)] (adds known (small, N u ** N w))
             (Inside (t (Zero ++ small), t whole))
         in Q.replace [a_is, c_is] th (Inside (t (Zero ++ (A ** D ++ B ** C)), t ((A ** C ++ B ** D) ++ Zero))) end)
    in by [one, two, three, th] goal end
  val (of_a, of_b) = (V (A, Zero), V (B, Zero))
  fun order_of_cuts goal =
    by [signed_order known (of_a, of_b), Q.equivalent [equation known (A ++ Zero, A), equation known (B ++ Zero, B)]
      (Inside (t (A ++ Zero), t (B ++ Zero)), Inside (a, b))] goal
  val (X1, X2, X3) = (["x"], ["x", "y"], ["x", "y", "z"])
  val proofs =
    [(X2, sign_law (Add (x', y'))), (X2, sign_law (Mul (x', y'))), (X1, sign_law (Neg x')), ([], sign_law nothing), ([], sign_law single),
     (X2, equal_law (Add (x', y'), Add (y', x'))), (X3, equal_law (Add (Add (x', y'), z'), Add (x', Add (y', z')))),
     (X1, equal_law (Add (x', nothing), x')), (X1, equal_law (Add (x', Neg x'), nothing)),
     (X2, equal_law (Mul (x', y'), Mul (y', x'))), (X3, equal_law (Mul (Mul (x', y'), z'), Mul (x', Mul (y', z')))),
     (X1, equal_law (Mul (x', single), x')), (X3, equal_law (Mul (x', Add (y', z')), Add (Mul (x', y'), Mul (x', z')))),
     (X2, total_law), (X3, transitive_law), (X2, antisymmetric_law), (X3, keeps_sum_law), (X2, keeps_product_law),
     ([], equal_law (Add (of_a, of_b), V (A ++ B, Zero))), ([], equal_law (Mul (of_a, of_b), V (A ** B, Zero))), ([], order_of_cuts)]
  val general = ListPair.mapEq (fn ((_, p), (xs, proof)) =>
    let
      fun goal (0, p) = p | goal (n, Implies (_, p)) = goal (n - 1, p) | goal _ = raise Fail "signed: goal"
      val th = case p of
          Implies (h, Implies (h', q)) =>
            if h = cut a then given [h, h'] (proof q) else for_signed xs (goal (List.length xs, p)) proof
        | _ => for_signed xs (goal (List.length xs, p)) proof
    in close system_names (given (signed_premises k) (close signed_names (is p th))) end) (signed_laws k, proofs)
end;

functor SignedNumbers (structure Before : STAGE03 structure S : STAGE04 where type stage03 = Before.theorem
                       val definitions : Kernel.theorem list) :
sig
  (* every signed_names p, for each p of signed_laws reals: the laws of all real numbers *)
  val real_numbers : S.theorem list
end =
struct
  structure Subtracted = Subtraction (structure Before = Before structure S = S val definitions = definitions)
  structure Cuts = SignedCuts (structure Before = Before structure S = S val definitions = definitions)
  structure Tools = Tools (structure Before = Before structure S = S val definitions = definitions)
  open Terms S Tools SignedNames
  fun is p th = Q.replace [] th p
  val {f, r, s, m, n, i} = SignedNames.reals
  val laws = List.map (fn th => values th [f, r, s, m, n, i]) Cuts.general
  (* what is known about fractions, with the names of bound variables of the premises. They are the same for all laws *)
  val known =
    let fun renamed (h :: hs, Implies (p, q)) = is p h :: renamed (hs, q) | renamed ([], _) = [] | renamed _ = raise Fail "signed: premises"
    in renamed (Subtracted.fractions @ Subtracted.product_of_fractions @ [Subtracted.fractions_distribute], statement (hd laws)) end
  val real_numbers = ListPair.mapEq (fn ((_, p), th) =>
    is (List.foldr Forall p signed_names) (List.foldl (fn (h, th) => use h th) th known)) (signed_laws SignedNames.reals, laws)
end;
