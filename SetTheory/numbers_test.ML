(* theory_chain/SetTheory/numbers_test.ML: the statements of numbers.ML, and a function that is defined by recursion. Load
   after numbers.ML and ../Stage01/kernel_test.ML (check, refused, finish). *)
functor NumberTests (structure Before : STAGE03 structure S : STAGE04 where type stage03 = Before.theorem) =
struct
  structure M = Numbers (structure Before = Before structure S = S val definitions = [])
  open Terms Names RelationNames NumberNames M.Tools
  val [a, d, g, m, n, x, y, z] = List.map Variable ["a", "d", "g", "m", "n", "x", "y", "z"]
  fun number t = In (t, Numbers)
  (* what recursion says about f *)
  fun result (a, g, d) =
    let val f = Recursion (a, g)
        val value = Value (f, n)
        fun numbers p = Forall ("n", Implies (number n, p))
    in And (Relation f, And (Function f, And (Equal (Domain f, Numbers), And (Equal (Value (f, zero), a),
         And (numbers (Equal (Value (f, after n), Value (g, value))), numbers (In (value, d))))))) end
  fun premises (a, g, d) = [In (a, d), Forall ("y", Implies (In (y, d), In (Value (g, y), d)))]
  (* no number is the number after itself: by induction *)
  val not_after_itself =
    let
      fun p t = Not (Equal (after t, t))
      val first = by [at [zero] M.after_is_not_zero (Implies (number zero, Not (Equal (after zero, zero)))), M.zero_is_number] (p zero)
      val step = S.generalisation "n" (by
        [at [after n, n] M.after_injective (chain [number (after n), number n, Equal (after (after n), after n)] (Equal (after n, n))),
         Rules.all_elim n M.after_is_number] (chain [number n, p n] (p (after n))))
    in M.induction ("n", p n) first step end
  val statements =
    [("zero is a number", M.zero_is_number, number zero),
     ("the number after a number", M.after_is_number, Forall ("n", Implies (number n, number (after n)))),
     ("zero is not after a number", M.after_is_not_zero, Forall ("n", Implies (number n, Not (Equal (after n, zero))))),
     ("different numbers have different numbers after them", M.after_injective,
        every ["n", "m"] (chain [number n, number m, Equal (after n, after m)] (Equal (n, m)))),
     ("recursion", M.recursion, every ["a", "g", "d"] (chain (premises (a, g, d)) (result (a, g, d)))),
     ("no number is after itself", not_after_itself, Forall ("n", Implies (number n, Not (Equal (after n, n)))))]
  (* two (x) = after (after x), for each number x; twice, with twice (zero) = zero and twice (after n) = two (twice (n)) *)
  fun second (x, y) = And (number x, Equal (y, after (after x)))
  val two = Pairs [] second
  val twice = Recursion (zero, two)
  val two_law = M.X.in_pairs [] second
  val two_function =
    let
      fun law z = at [x, z] two_law (chain [Set x, Set z] (Iff (In (Ordered (x, z), two), second (x, z))))
      val hyps = [Set x, Set y, Set z, In (Ordered (x, y), two), In (Ordered (x, z), two)]
      val known = List.map S.assume hyps
      fun equal z = by (law z :: known) (Equal (z, after (after x)))
    in Q.replace [] (close ["x", "y", "z"] (given hyps (Q.transitive (equal y) (Q.symmetric (equal z))))) (Function two) end
  (* y: if y is a number, then (two (y) = after (after y)) *)
  val two_value =
    let
      val h = S.assume (number y)
      val r = after (after y)
      val inside = at [y, r] two_law (chain [Set y, Set r] (Iff (In (Ordered (y, r), two), second (y, r))))
      val value = at [two, y, r] M.X.value (chain [Function two, Set y, Set r, In (Ordered (y, r), two)] (Equal (Value (two, y), r)))
      val r_number = use (use h (at [y] M.after_is_number (Implies (number y, number (after y)))))
                         (at [after y] M.after_is_number (Implies (number (after y), number r)))
    in close ["y"] (S.discharge (number y) (by [h, inside, value, two_function, N.element_is_set h, N.element_is_set r_number, Q.reflexive r]
         (Equal (Value (two, y), r)))) end
  val twice_one =
    let
      val h = S.assume (number y)
      val stays =
        let val r_number = by [h, at [y] M.after_is_number (Implies (number y, number (after y))),
                               at [after y] M.after_is_number (Implies (number (after y), number (after (after y))))] (number (after (after y)))
        in S.generalisation "y" (S.discharge (number y)
             (Q.replace [use h (at [y] two_value (Implies (number y, Equal (Value (two, y), after (after y)))))] r_number (number (Value (two, y))))) end
      val [zero_in, into] = premises (zero, two, Numbers)
      val whole = use (Q.replace [] stays into) (use M.zero_is_number
                    (at [zero, two, Numbers] M.recursion (chain [zero_in, into] (result (zero, two, Numbers)))))
      fun right th = Rules.and_right th
      val at_zero = Rules.and_left (right (right (right whole)))                              (* twice (zero) = zero *)
      val at_after = Rules.and_left (right (right (right (right whole))))
      val one = at [zero] at_after (Implies (number zero, Equal (Value (twice, after zero), Value (two, Value (twice, zero)))))
      val step = Q.replace [at_zero] (use M.zero_is_number one) (Equal (Value (twice, after zero), Value (two, zero)))
      val last = use M.zero_is_number (at [zero] two_value (Implies (number zero, Equal (Value (two, zero), after (after zero)))))
    in Q.transitive step last end
  fun rules system translated =
    let
      fun test (name, th, p) = check (system ^ ": " ^ name) (List.null (S.assumptions th) andalso S.statement th = p andalso translated th)
    in
      List.app test statements;
      test ("the function twice has the value 2 at 1", twice_one, Equal (Value (twice, after zero), after (after zero)));
      check (system ^ ": induction without the step for zero is refused") (refused (fn () =>
        M.induction ("n", Not (Equal (after n, n))) M.zero_is_number M.after_is_number))
    end
end;
structure NumbersInStage04 = NumberTests (structure Before = Stage03 structure S = Stage04);
val _ = NumbersInStage04.rules "numbers, Stage04" (fn _ => true);
val _ = finish ();
