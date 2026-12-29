(* theory_chain/SetTheory/arithmetic.ML: addition and multiplication of natural numbers, proved in Stage04. Load after
   numbers.ML. Untrusted: each step is made by S.

   The function for m + n as a class of pairs is a large term, and in f(x) the term x stands several times. So the laws are
   proved for a variable p in place of this function, from the three theorems that recursion gives. The class is put for p
   only once, at the end. The same for m * n and a variable q. *)
structure ArithmeticNames =
struct
  local
    open Terms Names RelationNames NumberNames
    (* t with new names for its bound variables, the n-th is name.n, and then the terms given for the variables xs of t. Such a
       name is never free in a term that is given. So the same term results from any way to put terms into it *)
    fun symbol name xs t =
      let
        val count = ref 0
        fun bound (x, p) =
          let val z = (count := !count + 1; name ^ "." ^ Int.toString (!count))
          in (z, substitute (Variable z, x, formula p)) end
        and formula p =
          case p of
            False => False
          | In (s, t) => let val s = term s in In (s, term t) end
          | Implies (p, q) => let val p = formula p in Implies (p, formula q) end
          | Forall xp => Forall (bound xp)
          | Defined (d, ts) => Defined (d, List.map term ts)
        and term t = case t of Variable _ => t | Class xp => Class (bound xp)
        val body = term t
        val places = List.map (fn x => (x, name ^ ".place." ^ x)) xs
        val body = List.foldl (fn ((x, z), t) => substitute_in_term (Variable z, x, t)) body places
      in fn ts => ListPair.foldlEq (fn ((_, z), t, body) => substitute_in_term (t, z, body)) body (places, ts) end
    val [m, n, p] = List.map Variable ["m", "n", "p"]
    val after_term = symbol "after" ["n"] (Single n)
    val value_term = symbol "value" ["p", "m", "n"] (Value (p, Ordered (m, n)))
  in
    fun After t = after_term [t]                                                                (* t + 1 *)
    fun At p (s, t) = value_term [p, s, t]                                                      (* p(s, t) *)
    fun number t = In (t, Numbers)
    (* x is a pair (a, b) of numbers, and y = h(a, b) *)
    fun operation ts h (x, y) =
      let
        val used = List.concat (List.map variables_of_term (x :: y :: ts))
        val a = L.other_than used
        val b = L.other_than (a :: used)
        val (a', b') = (Variable a, Variable b)
      in Exists (a, Exists (b, And (number a', And (number b', And (Equal (x, Ordered (a', b')), Equal (y, h (a', b'))))))) end
    (* the function with the value h(m, n) for numbers m and n. ts: the terms in h *)
    fun Operation ts h = Pairs ts (operation ts h)
    val Next = Pairs [] (fn (x, y) => And (number x, Equal (y, After x)))                       (* x to x + 1 *)
    fun plus_term (s, t) = Value (Recursion (s, Next), t)
    val Plus = Operation [] plus_term
    fun Add (p, s) = Pairs [p, s] (fn (x, y) => And (number x, Equal (y, At p (x, s))))         (* x to p(x, s) *)
    fun times_term p (s, t) = Value (Recursion (zero, Add (p, s)), t)
    val times_for = symbol "times" ["p"] (Operation [p] (times_term p))
    fun TimesFor p = times_for [p]
    val Times = TimesFor Plus

    fun numbers xs f = List.foldr (fn (x, f) => Forall (x, Implies (number (Variable x), f))) f xs
    (* what recursion says about addition p and multiplication q *)
    fun additions p = [numbers ["m"] (Equal (At p (m, zero), m)),
      numbers ["m", "n"] (Equal (At p (m, After n), After (At p (m, n)))), numbers ["m", "n"] (number (At p (m, n)))]
    fun multiplications p q = [numbers ["m"] (Equal (At q (m, zero), zero)),
      numbers ["m", "n"] (Equal (At q (m, After n), At p (At q (m, n), m))), numbers ["m", "n"] (number (At q (m, n)))]
    val y = Variable "y"
    fun plus_laws p = [numbers ["n"] (Equal (At p (zero, n), n)), numbers ["m", "n"] (Equal (At p (m, n), At p (n, m))),
      numbers ["m", "y", "n"] (Equal (At p (At p (m, y), n), At p (m, At p (y, n))))]
    fun times_laws p q = [numbers ["m", "n"] (Equal (At q (m, n), At q (n, m))),
      numbers ["m", "y", "n"] (Equal (At q (m, At p (y, n)), At p (At q (m, y), At q (m, n)))),
      numbers ["m", "y", "n"] (Equal (At q (At q (m, y), n), At q (m, At q (y, n))))]
  end
end;

functor Arithmetic (structure Before : STAGE03 structure S : STAGE04 where type stage03 = Before.theorem
                    val definitions : Kernel.theorem list) :
sig
  (* the theorems additions, plus_laws, multiplications and times_laws, for Plus and Times *)
  val addition : S.theorem list
  val laws_of_addition : S.theorem list
  val multiplication : S.theorem list
  val laws_of_multiplication : S.theorem list
  val zero_is_number : S.theorem
  val after_is_number : S.theorem                                    (* numbers ["n"] (number (After n)) *)
  (* th known ts: the theorem (numbers [...] p) for the terms ts, which are numbers by the premises known *)
  val law : S.theorem -> S.theorem list -> Terms.term list -> S.theorem
  val follow : S.theorem list -> S.theorem                           (* from (r = s), (s = t), ...: (r = t) *)
  (* from (s = t): (After s = After t); for a closed class p and a term r, also (p(s, r) = p(t, r)) *)
  val in_after : S.theorem -> S.theorem
  val in_left : Terms.term -> Terms.term -> S.theorem -> S.theorem
end =
struct
  structure M = Numbers (structure Before = Before structure S = S val definitions = definitions)
  open Terms S M.Tools.Rules M.Tools Names RelationNames NumberNames ArithmeticNames
  val [m, n, p, q, x, y, z] = List.map Variable ["m", "n", "p", "q", "x", "y", "z"]
  val (m', n') = (Variable "m'", Variable "n'")
  fun name (Variable x) = x | name _ = raise Fail "name"
  fun for_numbers xs th = List.foldr (fn (x, th) => generalisation (name x) (discharge (number x) th)) th xs
  (* terms for the first variables of a closed theorem, all at once. First these variables get the names arg.1, arg.2, ..., so
     that a term with a variable of the theorem is no problem. Between the quantifiers there may be premises *)
  fun values th ts =
    let
      fun arg i = "arg." ^ Int.toString i
      fun open_all _ [] th = (th, [])
        | open_all i (t :: ts) th =
            (case statement th of
               Implies (h, _) => let val (th, hs) = open_all i (t :: ts) (use (assume h) th) in (th, h :: hs) end
             | _ => open_all (i + 1) ts (all_elim (Variable (arg i)) th))
      fun premises (th, hs) = case statement th of
          Implies (h, _) => if List.null hs then (th, []) else (use (assume h) th, hs @ [h]) | _ => (th, hs)
      val (th, hs) = premises (open_all 1 ts th)
      val th = close (List.tabulate (List.length ts, fn i => arg (i + 1))) (given hs th)
    in (List.foldl (fn (t, th) => all_elim t th) th ts, List.length hs) end
  (* the same for a theorem numbers [...] f, and terms that are numbers by the premises known *)
  fun law th known ts =
    let val (th, _) = values th ts
    in List.foldl (fn (t, th) => use (by known (number t)) th) th ts end
  fun follow (th :: ths) = List.foldl (fn (next, th) => Q.transitive th next) th ths        (* s = t, t = r, ... *)
    | follow [] = raise Fail "follow"
  val turned = Q.symmetric
  val zero_in = M.zero_is_number
  val zero_is_number = zero_in
  fun is f th = Q.replace [] th f

  val after_is_number = is (numbers ["n"] (number (After n))) M.after_is_number
  fun after_in known t = law after_is_number known [t]
  (* from (s = t): (After s = After t), and (p(s, r) = p(t, r)), (p(r, s) = p(r, t)) for a variable p *)
  fun congruence f =
    let val e = Equal (x, y)
    in close ["x", "y"] (discharge e (Q.equal [assume e] (f x, f y))) end
  fun by_congruence th ts e = case statement e of
      Defined ("=", [s, t]) => use e (#1 (values th (ts @ [s, t]))) | _ => raise Fail "by_congruence"
  val after_congruence = congruence After
  val in_after = by_congruence after_congruence []
  val left_congruence = generalisation "p" (generalisation "z" (congruence (fn x => At p (x, z))))
  val right_congruence = generalisation "p" (generalisation "z" (congruence (fn x => At p (z, x))))
  fun in_left p r e = by_congruence left_congruence [p, r] e
  fun in_right p r e = by_congruence right_congruence [p, r] e

  (* the function f = {(x, y) | x is a number and y = h(x)}. inside: for the number y, h(y) is a number.
     Then f(y) = h(y) for each number y *)
  fun value_law ts h inside =
    let
      fun c (x, y) = And (number x, Equal (y, h x))
      val f = Pairs ts c
      val pairs = M.X.in_pairs ts c
      fun at_pair (s, t) = at [s, t] pairs (chain [Set s, Set t] (Iff (In (Ordered (s, t), f), c (s, t))))
      val function =
        let
          val hyps = [Set x, Set y, Set z, In (Ordered (x, y), f), In (Ordered (x, z), f)]
          fun equal t = by (at_pair (x, t) :: List.map assume hyps) (Equal (t, h x))
        in is (Function f) (close ["x", "y", "z"] (given hyps (follow [equal y, turned (equal z)]))) end
      val g = assume (number y)
      val value = at [f, y, h y] M.X.value (chain [Function f, Set y, Set (h y), In (Ordered (y, h y), f)] (Equal (Value (f, y), h y)))
    in for_numbers [y] (by [g, function, value, at_pair (y, h y), Q.reflexive (h y), N.element_is_set g, N.element_is_set inside]
         (Equal (Value (f, y), h y))) end

  (* the same for f = Operation ts h, from inside: for the numbers m and n, h(m, n) is a number. ts: variables *)
  fun operation_law ts h inside =
    let
      val f = Operation ts h
      val c = operation ts h
      val pairs = M.X.in_pairs ts c
      fun at_pair (s, t) = at [s, t] pairs (chain [Set s, Set t] (Iff (In (Ordered (s, t), f), c (s, t))))
      val equals = [Equal (m, m'), Equal (n, n')]
      val same_values = given equals (Q.equal (List.map assume equals) (h (m, n), h (m', n')))
      val function =
        let
          val hyps = [Set x, Set y, Set z, In (Ordered (x, y), f), In (Ordered (x, z), f)]
          val known = List.map assume hyps
          fun set t = discharge (number t) (N.element_is_set (assume (number t)))
          val th = take "m" (by (at_pair (x, y) :: known) (c (x, y))) (fn a => take "n" a (fn a =>
            take "m'" (by (at_pair (x, z) :: known) (c (x, z))) (fn b => take "n'" b (fn b =>
              let
                (* the names of bound variables as in the terms below *)
                fun body y (m, n) = And (number m, And (number n, And (Equal (x, Ordered (m, n)), Equal (y, h (m, n)))))
                val (a, b) = (is (body y (m, n)) a, is (body z (m', n')) b)
                val same = follow [turned (by [a] (Equal (x, Ordered (m, n)))), by [b] (Equal (x, Ordered (m', n')))]
                val equal = by [a, b, same, set m, set n, set m', set n', at [m, n, m', n'] M.X.ordered_equal
                  (chain [Set m, Set n, Set m', Set n', Equal (Ordered (m, n), Ordered (m', n'))] (And (Equal (m, m'), Equal (n, n'))))]
                  (And (Equal (m, m'), Equal (n, n')))
              in follow [by [a] (Equal (y, h (m, n))), use (and_right equal) (use (and_left equal) same_values),
                   turned (by [b] (Equal (z, h (m', n'))))] end))))
        in is (Function f) (close ["x", "y", "z"] (given hyps th)) end
      val pair = Ordered (m, n)
      val r = h (m, n)
      val (one, two) = (assume (number m), assume (number n))
      val pair_set = by [N.element_is_set one, N.element_is_set two, N.ordered_is_set (m, n)] (Set pair)
      val holds = case c (pair, r) of
          Implies (Forall (a, Implies (some_b, False)), False) =>
            (case substitute (m, a, some_b) of
               Implies (Forall (b, Implies (body, False)), False) =>
                 witness (m, a, some_b) (witness (n, b, body) (by [one, two, Q.reflexive pair, Q.reflexive r]
                   (And (number m, And (number n, And (Equal (pair, pair), Equal (r, r)))))))
             | _ => raise Fail "operation_law")
        | _ => raise Fail "operation_law"
      val value = at [f, pair, r] M.X.value (chain [Function f, Set pair, Set r, In (Ordered (pair, r), f)] (Equal (Value (f, pair), r)))
      val th = by [function, pair_set, N.element_is_set inside, holds, at_pair (pair, r), value] (Equal (Value (f, pair), r))
    in for_numbers [m, n] (is (Equal (At f (m, n), r)) th) end

  (* from recursion: f(zero) = a, (all n (f(After n) = h(f(n)))) and (all n (f(n) is a number)), for f = Recursion (a, g), where
     g is the function of value_law *)
  fun recursion_laws (a, g, h) a_in inside values =
    let
      val f = Recursion (a, g)
      val value = Value (f, n)
      val parts = [Equal (Value (f, zero), a), numbers ["n"] (Equal (Value (f, after n), Value (g, value))), numbers ["n"] (number value)]
      val at_y = assume (number y)
      val stays = for_numbers [y] (Q.replace [turned (law values [at_y] [y])] inside (number (Value (g, y))))
      val step = numbers ["y"] (number (Value (g, y)))
      val whole = by [a_in, is step stays,
          at [a, g, Numbers] M.recursion (chain [number a, step] (And (Relation f, And (Function f, And (Equal (Domain f, Numbers),
            And (hd parts, And (hd (tl parts), hd (tl (tl parts)))))))))]
      fun part i = whole (List.nth (parts, i))
      val known = [assume (number n)]
      val at_n = law (part 2) known [n]
      val next = at [value] values (Implies (number value, Equal (Value (g, value), h value)))
      val shape = Q.equal [is (Equal (After n, after n)) (Q.reflexive (after n))] (Value (f, After n), Value (f, after n))
      val after_n = follow [shape, law (part 1) known [n], use at_n next]
    in {zero = part 0, after = for_numbers [n] after_n, number = part 2} end
  val at_m = assume (number m)
  val at_n = assume (number n)
  val at_y = assume (number y)

  (* the three laws for the function f = Operation ts h, from the same laws for h *)
  fun operation_laws ts h {zero = z0, after = z1, number = z2} (first, second, third, last) =
    let
      val h_number = law z2 [at_n] [n]
      val op_law = operation_law ts h h_number
      val f = Operation ts h
      fun value known (s, t) = is (Equal (At f (s, t), h (s, t))) (law op_law known [s, t])
      val n1 = after_in [at_n] n
    in [is first (for_numbers [m] (follow [value [at_m, zero_in] (m, zero), z0])),
        is second (for_numbers [m, n] (follow [value [at_m, n1] (m, After n), law z1 [at_n] [n], last (turned (value [at_m, at_n] (m, n)))])),
        is third (for_numbers [m, n] (Q.replace [turned (value [at_m, at_n] (m, n))] h_number (number (At f (m, n)))))] end
  val addition =
    let
      val inside = after_in [at_y] y
      val laws = recursion_laws (m, Next, After) at_m inside (value_law [] After inside)
      val [first, second, third] = additions Plus
    in operation_laws [] plus_term laws (first, second, third, in_after) end

  (* (all k (k is a number -> s(k) = t(k))) by induction, from the proof for zero and the proof of the step: it gets s(n) = t(n) *)
  fun by_induction (s, t) first step =
    let fun c k = Equal (s k, t k)
    in M.induction ("k", c (Variable "k")) first (is (Forall ("n", Implies (number n, Implies (c n, c (after n)))))
         (generalisation "n" (given [number n, c n] (step (assume (c n)))))) end

  (* ---- the laws of addition, for p ---- *)
  val known_p = List.map assume (additions p)
  fun part ths i known ts = law (List.nth (ths, i)) known ts
  val (p0, pa, pn) = (part known_p 0, part known_p 1, part known_p 2)
  fun plus (s, t) = At p (s, t)
  val zero_plus = by_induction (fn k => plus (zero, k), fn k => k) (p0 [zero_in] [zero])
    (fn e => follow [pa [zero_in, at_n] [zero, n], in_after e])
  val after_plus =                                         (* (m + 1) + n = (m + n) + 1 *)
    let val m1 = after_in [at_m] m
    in for_numbers [m] (by_induction (fn k => plus (After m, k), fn k => After (plus (m, k)))
         (follow [p0 [m1] [After m], turned (in_after (p0 [at_m] [m]))])
         (fn e => follow [pa [m1, at_n] [After m, n], in_after e, turned (in_after (pa [at_m, at_n] [m, n]))])) end
  val plus_commutative = for_numbers [m] (by_induction (fn k => plus (m, k), fn k => plus (k, m))
    (follow [p0 [at_m] [m], turned (law zero_plus [at_m] [m])])
    (fn e => follow [pa [at_m, at_n] [m, n], in_after e, turned (law after_plus [at_m, at_n] [n, m])]))
  val plus_associative =
    let val my = pn [at_m, at_y] [m, y]
    in for_numbers [m, y] (by_induction (fn k => plus (plus (m, y), k), fn k => plus (m, plus (y, k)))
         (follow [p0 [my] [plus (m, y)], turned (in_right p m (p0 [at_y] [y]))])
         (fn e => follow [pa [my, at_n] [plus (m, y), n], in_after e, turned (pa [at_m, pn [at_y, at_n] [y, n]] [m, plus (y, n)]),
            turned (in_right p m (pa [at_y, at_n] [y, n]))])) end
  val laws_p = ListPair.mapEq (fn (f, th) => is f th) (plus_laws p, [zero_plus, plus_commutative, plus_associative])
  (* a theorem with the assumptions additions p, for Plus *)
  fun for_plus th = List.foldl (fn (a, th) => use a th) (all_elim Plus (generalisation "p" (given (additions p) th))) addition
  val laws_of_addition = List.map for_plus laws_p

  (* ---- multiplication, for p ---- *)
  val times_for_p =
    let
      val inside = pn [at_y, at_m] [y, m]
      fun h x = plus (x, m)
      val laws = recursion_laws (zero, Add (p, m), h) zero_in inside (value_law [p, m] h inside)
      val [first, second, third] = multiplications p (TimesFor p)
    in operation_laws [p] (times_term p) laws (first, second, third, in_left p m) end

  val known_q = List.map assume (multiplications p q)
  val (t0, ta, tn) = (part known_q 0, part known_q 1, part known_q 2)
  fun times (s, t) = At q (s, t)
  fun ps known ts = law plus_associative known ts
  (* (r + s) + t = (r + t) + s *)
  fun exchange known (r, s, t) =
    follow [ps known [r, s, t], in_right p r (law plus_commutative known [s, t]), turned (ps known [r, t, s])]
  val zero_times = by_induction (fn k => times (zero, k), fn _ => zero) (t0 [zero_in] [zero])
    (fn e => follow [ta [zero_in, at_n] [zero, n], in_left p zero e, p0 [zero_in] [zero]])
  val after_times =                                        (* (m + 1) * n = m * n + n *)
    let val m1 = after_in [at_m] m
    in for_numbers [m] (by_induction (fn k => times (After m, k), fn k => plus (times (m, k), k))
         (follow [t0 [m1] [After m], turned (follow [p0 [tn [at_m, zero_in] [m, zero]] [times (m, zero)], t0 [at_m] [m]])])
         (fn e =>
           let
             val mn = tn [at_m, at_n] [m, n]
             val sum = plus (times (m, n), n)
             val known = [at_m, at_n, mn, m1, pn [mn, at_n] [times (m, n), n], pn [mn, at_m] [times (m, n), m]]
           in follow [ta known [After m, n], in_left p (After m) e, pa known [sum, m], in_after (exchange known (times (m, n), n, m)),
                turned (pa known [plus (times (m, n), m), n]), turned (in_left p (After n) (ta known [m, n]))] end)) end
  val times_commutative = for_numbers [m] (by_induction (fn k => times (m, k), fn k => times (k, m))
    (follow [t0 [at_m] [m], turned (law zero_times [at_m] [m])])
    (fn e => follow [ta [at_m, at_n] [m, n], in_left p m e, turned (law after_times [at_m, at_n] [n, m])]))
  val distributive =
    let val my = tn [at_m, at_y] [m, y]
    in for_numbers [m, y] (by_induction (fn k => times (m, plus (y, k)), fn k => plus (times (m, y), times (m, k)))
         (follow [in_right q m (p0 [at_y] [y]), turned (p0 [my] [times (m, y)]), turned (in_right p (times (m, y)) (t0 [at_m] [m]))])
         (fn e =>
           let val known = [at_m, at_y, at_n, my, tn [at_m, at_n] [m, n], pn [at_y, at_n] [y, n]]
           in follow [in_right q m (pa known [y, n]), ta known [m, plus (y, n)], in_left p m e, ps known [times (m, y), times (m, n), m],
                turned (in_right p (times (m, y)) (ta known [m, n]))] end)) end
  val times_associative =
    let val my = tn [at_m, at_y] [m, y]
    in for_numbers [m, y] (by_induction (fn k => times (times (m, y), k), fn k => times (m, times (y, k)))
         (follow [t0 [my] [times (m, y)], turned (follow [in_right q m (t0 [at_y] [y]), t0 [at_m] [m]])])
         (fn e =>
           let val known = [at_m, at_y, at_n, my, tn [at_y, at_n] [y, n]]
           in follow [ta known [times (m, y), n], in_left p (times (m, y)) e, turned (law distributive known [m, times (y, n), y]),
                turned (in_right q m (ta known [y, n]))] end)) end
  val laws_q = ListPair.mapEq (fn (f, th) => is f th) (times_laws p q, [times_commutative, distributive, times_associative])
  (* a theorem with the assumptions multiplications p q, for TimesFor p *)
  fun for_times th =
    List.foldl (fn (a, th) => use a th) (all_elim (TimesFor p) (generalisation "q" (given (multiplications p q) th))) times_for_p
  val multiplication = List.map for_plus times_for_p
  val laws_of_multiplication = List.map (for_plus o for_times) laws_q
end;
