(* theory_chain/SetTheory/order.ML: cancellation and the order of the natural numbers, proved in Stage04. Load after arithmetic.ML.
   Untrusted: each step is made by S.

   (m is at most n) if (m + c = n) for some number c. As in arithmetic.ML, the laws are proved for variables p and q in place of
   addition and multiplication, and the two classes are put in once, at the end. *)
structure OrderNames =
struct
  local
    open Terms NumberNames ArithmeticNames
    val [m, n, y] = List.map Variable ["m", "n", "y"]
  in
    (* s is at most t, with p as addition: (exists c (c is a number and p(s, c) = t)) *)
    fun AtMost p (s, t) =
      let val c = L.other_than (List.concat (List.map variables_of_term [p, s, t]))
      in Exists (c, And (number (Variable c), Equal (At p (s, Variable c), t))) end
    fun cancel_laws p q =
      [numbers ["m", "y", "n"] (Implies (Equal (At p (m, n), At p (y, n)), Equal (m, y))),
       numbers ["m", "y", "n"] (Implies (Not (Equal (n, zero)), Implies (Equal (At q (m, n), At q (y, n)), Equal (m, y))))]
    fun order_laws p q =
      [numbers ["n"] (AtMost p (zero, n)),
       numbers ["n"] (AtMost p (n, n)),
       numbers ["m", "y", "n"] (Implies (AtMost p (m, y), Implies (AtMost p (y, n), AtMost p (m, n)))),
       numbers ["m", "n"] (Implies (AtMost p (m, n), Implies (AtMost p (n, m), Equal (m, n)))),
       numbers ["m", "n"] (Or (AtMost p (m, n), AtMost p (n, m))),
       numbers ["m", "y", "n"] (Implies (AtMost p (m, y), AtMost p (At p (m, n), At p (y, n)))),
       numbers ["m", "y", "n"] (Implies (AtMost p (m, y), AtMost p (At q (m, n), At q (y, n))))]
  end
end;

functor Order (structure Before : STAGE03 structure S : STAGE04 where type stage03 = Before.theorem
               val definitions : Kernel.theorem list) :
sig
  val cancellation : S.theorem list                        (* cancel_laws, for Plus and Times *)
  val laws_of_order : S.theorem list                       (* order_laws, for Plus and Times *)
end =
struct
  structure M = Numbers (structure Before = Before structure S = S val definitions = definitions)
  structure A = Arithmetic (structure Before = Before structure S = S val definitions = definitions)
  open Terms S M.Tools.Rules M.Tools Names NumberNames ArithmeticNames OrderNames
  val [m, n, p, q, y, c, d] = List.map Variable ["m", "n", "p", "q", "y", "c", "d"]
  val (law, follow, turned) = (A.law, A.follow, Q.symmetric)
  fun is f th = Q.replace [] th f
  fun for_numbers xs th = List.foldr (fn (x, th) => generalisation x (discharge (number (Variable x)) th)) th xs
  val zero_in = A.zero_is_number
  fun after_in known t = law A.after_is_number known [t]
  val [at_m, at_n, at_y, at_c, at_d] = List.map (assume o number) [m, n, y, c, d]
  (* (all n (n is a number -> f n)), from f zero and a proof of f (After n) from the theorem f n *)
  fun by_induction f first step =
    M.induction ("n", f n) first (is (Forall ("n", Implies (number n, Implies (f n, f (after n)))))
      (generalisation "n" (given [number n, f n] (step (assume (f n))))))
  (* from a proof of r with the premise f: (f -> r) *)
  fun from f proof = discharge f (proof (assume f))

  val injective = for_numbers ["n", "m"] (is (Implies (Equal (After n, After m), Equal (n, m)))
    (use at_m (use at_n (values M.after_injective [n, m]))))
  val not_zero = is (numbers ["n"] (Not (Equal (After n, zero)))) M.after_is_not_zero

  (* ---- addition, for p ---- *)
  val known_p = List.map assume (additions p @ plus_laws p)
  fun part ths i known ts = law (List.nth (ths, i)) known ts
  val [p0, pa, pn, zero_plus, commute, associate] = List.tabulate (6, part known_p)
  fun plus (s, t) = At p (s, t)
  fun left s e = (case statement e of Defined ("=", [a, b]) =>
      Q.equal [e] (plus (a, s), plus (b, s)) | _ => raise Fail "left")
  fun right s e = (case statement e of Defined ("=", [a, b]) =>
      Q.equal [e] (plus (s, a), plus (s, b)) | _ => raise Fail "right")
  (* (r + s) + t = (r + t) + s *)
  fun exchange known (r, s, t) =
    follow [associate known [r, s, t], right r (commute known [s, t]), turned (associate known [r, t, s])]
  val cancel =
    let fun f k = Implies (Equal (plus (m, k), plus (y, k)), Equal (m, y))
    in for_numbers ["m", "y"] (by_induction f
         (from (Equal (plus (m, zero), plus (y, zero))) (fn e => follow [turned (p0 [at_m] [m]), e, p0 [at_y] [y]]))
         (fn before_it => from (Equal (plus (m, After n), plus (y, After n))) (fn e =>
            let val e = follow [turned (pa [at_m, at_n] [m, n]), e, pa [at_y, at_n] [y, n]]
            in use (use e (law injective [pn [at_m, at_n] [m, n], pn [at_y, at_n] [y, n]] [plus (m, n), plus (y, n)])) before_it end))) end
  (* from (r + s = r + t): (s = t) *)
  fun cancel_left known (r, s, t) e = use (follow [commute known [s, r], e, commute known [r, t]]) (law cancel known [s, t, r])
  (* (m + n = 0 -> n = 0) *)
  val no_sum =
    let fun f k = Implies (Equal (plus (m, k), zero), Equal (k, zero))
    in for_numbers ["m"] (by_induction f (discharge (Equal (plus (m, zero), zero)) (Q.reflexive zero))
         (fn _ => from (Equal (plus (m, After n), zero)) (fn e =>
            by [follow [turned (pa [at_m, at_n] [m, n]), e], law not_zero [pn [at_m, at_n] [m, n]] [plus (m, n)]] (Equal (After n, zero))))) end

  (* ---- order ---- *)
  (* from (s + r = t): s is at most t *)
  fun at_most known (s, r, t) e =
    (case AtMost p (s, t) of
       f as Implies (Forall (x, Implies (body, False)), False) =>
         is f (witness (r, x, body) (by [law (generalisation "n" (discharge (number n) at_n)) known [r], e] (And (number r, Equal (plus (s, r), t)))))
     | _ => raise Fail "at_most")
  (* from (s is at most t) and a proof of r, which gets (x is a number) and (s + x = t): r. x is new *)
  fun difference x (s, t) th proof =
    take x (is (AtMost p (s, t)) th) (fn a => proof (by [a] (number (Variable x))) (by [a] (Equal (plus (s, Variable x), t))))
  fun le (s, t) = AtMost p (s, t)
  val zero_least = for_numbers ["n"] (at_most [at_n] (zero, n, n) (zero_plus [at_n] [n]))
  val reflexive = for_numbers ["n"] (at_most [zero_in] (n, zero, n) (p0 [at_n] [n]))
  val transitive = for_numbers ["m", "y", "n"] (from (le (m, y)) (fn one => from (le (y, n)) (fn two =>
    difference "c" (m, y) one (fn c_in => fn e => difference "d" (y, n) two (fn d_in => fn e' =>
      at_most [pn [c_in, d_in] [c, d]] (m, plus (c, d), n)
        (follow [turned (associate [at_m, c_in, d_in] [m, c, d]), left d e, e']))))))
  val antisymmetric = for_numbers ["m", "n"] (from (le (m, n)) (fn one => from (le (n, m)) (fn two =>
    difference "c" (m, n) one (fn c_in => fn e => difference "d" (n, m) two (fn d_in => fn e' =>
      let
        val known = [at_m, at_n, c_in, d_in, zero_in, pn [c_in, d_in] [c, d]]
        val sum = follow [turned (associate known [m, c, d]), left d e, e', turned (p0 known [m])]
        val none = use (cancel_left known (m, plus (c, d), zero) sum) (law no_sum known [c, d])
      in follow [turned e', right n none, p0 known [n]] end)))))
  val total =
    let
      fun either (s, t) = Or (le (s, t), le (t, s))
      (* (y + n = m -> one of (m, y + 1) is at most the other) *)
      val step =
        let
          fun f k = Implies (Equal (plus (y, k), m), either (m, After y))
          val y1 = after_in [at_y] y
          val first = from (Equal (plus (y, zero), m)) (fn e =>
            let val known = [at_m, at_y, zero_in, after_in [zero_in] zero]
                val same = follow [turned e, p0 known [y]]                                   (* m = y *)
                val e = follow [pa known [m, zero], A.in_after (p0 known [m]), A.in_after same]
            in by [at_most known (m, After zero, After y) e] (either (m, After y)) end)
          val next = from (Equal (plus (y, After n), m)) (fn e =>
            let val known = [at_m, at_y, at_n, y1]
                val e = follow [commute known [After y, n], pa known [n, y], A.in_after (commute known [n, y]), turned (pa known [y, n]), e]
            in by [at_most known (After y, n, m) e] (either (m, After y)) end)
        in for_numbers ["m", "y"] (by_induction f first (fn _ => next)) end
      val first = by [law zero_least [at_m] [m]] (either (m, zero))
      fun next before_it =
        let
          val below = from (le (m, n)) (fn a => difference "d" (m, n) a (fn d_in => fn e =>
            by [at_most [after_in [d_in] d] (m, After d, After n) (follow [pa [at_m, d_in] [m, d], A.in_after e])] (either (m, After n))))
          val above = from (le (n, m)) (fn a => difference "d" (n, m) a (fn d_in => fn e => use e (law step [at_m, at_n, d_in] [m, n, d])))
        in by [before_it, below, above] (either (m, After n)) end
    in for_numbers ["m"] (by_induction (fn k => either (m, k)) first next) end
  val plus_monotone = for_numbers ["m", "y", "n"] (from (le (m, y)) (fn a => difference "c" (m, y) a (fn c_in => fn e =>
    at_most [c_in] (plus (m, n), c, plus (y, n)) (follow [exchange [at_m, at_n, c_in] (m, n, c), left n e]))))

  (* ---- multiplication, for q ---- *)
  val known_q = List.map assume (multiplications p q @ times_laws p q)
  val [t0, ta, tn, times_commute, distribute, _] = List.tabulate (6, part known_q)
  fun times (s, t) = At q (s, t)
  fun times_left s e = (case statement e of Defined ("=", [a, b]) =>
      Q.equal [e] (times (a, s), times (b, s)) | _ => raise Fail "times_left")
  (* (r + s) * t = r * t + s * t *)
  fun distribute_right known (r, s, t) =
    follow [times_commute (pn known [r, s] :: known) [plus (r, s), t], distribute known [t, r, s],
      Q.equal [times_commute known [t, r], times_commute known [t, s]] (plus (times (t, r), times (t, s)), plus (times (r, t), times (s, t)))]
  val times_monotone = for_numbers ["m", "y", "n"] (from (le (m, y)) (fn a => difference "c" (m, y) a (fn c_in => fn e =>
    at_most [tn [c_in, at_n] [c, n]] (times (m, n), times (c, n), times (y, n))
      (follow [turned (distribute_right [at_m, at_n, c_in] (m, c, n)), times_left n e]))))
  val cancel_factor =
    let
      val k = After n
      fun same (s, t) = Equal (times (s, k), times (t, k))
      val half =                                           (* the case that m is at most y *)
        for_numbers ["m", "y", "n"] (from (le (m, y)) (fn a => from (same (m, y)) (fn e =>
          difference "c" (m, y) a (fn c_in => fn e' =>
            let
              val known = [at_m, at_y, at_n, c_in, zero_in, after_in [at_n] n]
              val [mk, ck, cn] = List.map (tn known) [[m, k], [c, k], [c, n]]
              val sum = follow [turned (distribute_right known (m, c, k)), times_left k e', turned e, turned (p0 [mk] [times (m, k)])]
              val none = cancel_left (mk :: ck :: known) (times (m, k), times (c, k), zero) sum
              val none = use (follow [turned (ta known [c, n]), none]) (law no_sum (cn :: known) [times (c, n), c])
            in follow [turned (p0 known [m]), turned (right m none), e'] end))))
      fun f k = Implies (Not (Equal (k, zero)), Implies (Equal (times (m, k), times (y, k)), Equal (m, y)))
      fun next _ =
        let
          val known = [at_m, at_y, at_n]
          val e = assume (same (m, y))
          val one = law half known [m, y, n]
          val two = from (le (y, m)) (fn a => turned (use (turned e) (use a (law half known [y, m, n]))))
        in by [discharge (same (m, y)) (by [law total known [m, y], one, two, e] (Equal (m, y)))] (f k) end
    in for_numbers ["m", "y"] (by_induction f (by [Q.reflexive zero] (f zero)) next) end

  (* Plus and Times for p and q *)
  local
    val premises = additions p @ plus_laws p @ multiplications p q @ times_laws p q
    val proved = A.addition @ A.laws_of_addition @ A.multiplication @ A.laws_of_multiplication
  in
    fun put_in_classes (f, th) = List.foldl (fn (a, th) => use a th) (values (close ["p", "q"] (given premises (is f th))) [Plus, Times]) proved
    (* laws: cancel_laws or order_laws *)
    fun finished laws ths =
      ListPair.mapEq (fn (f, th) => is f th) (laws Plus Times, ListPair.mapEq put_in_classes (laws p q, ths))
  end
  val cancellation = finished cancel_laws [cancel, cancel_factor]
  val laws_of_order = finished order_laws [zero_least, reflexive, transitive, antisymmetric, total, plus_monotone, times_monotone]
end;
