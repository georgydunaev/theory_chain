(* theory_chain/SetTheory/arithmetic_test.ML: the statements of arithmetic.ML, and two small sums. Load after arithmetic.ML and
   ../Stage01/kernel_test.ML (check, finish). *)
structure A = Arithmetic (structure Before = Stage03 structure S = Stage04 val definitions = []);
val _ =
  let
    open Terms NumberNames ArithmeticNames
    fun test name (th, p) = check ("arithmetic: " ^ name) (List.null (Stage04.assumptions th) andalso Stage04.statement th = p)
    fun all name ths ps = ListPair.appEq (test name) (ths, ps)
    val [m, n, y] = List.map Variable ["m", "n", "y"]
    fun every xs p = List.foldr (fn (x, p) => Forall (x, Implies (number (Variable x), p))) p xs
    (* m + 0 = m, and so on. first ... fifth: numerals *)
    fun numeral 0 = zero | numeral i = After (numeral (i - 1))
    fun is_number 0 = A.zero_is_number | is_number i = A.law A.after_is_number [is_number (i - 1)] [numeral (i - 1)]
    val [plus_zero, plus_after, _] = A.addition
    val [times_zero, times_after, _] = A.multiplication
    (* (i + j = the numeral of i + j), and the same for i * j *)
    fun sum i 0 = A.law plus_zero [is_number i] [numeral i]
      | sum i j = A.follow [A.law plus_after [is_number i, is_number (j - 1)] [numeral i, numeral (j - 1)], A.in_after (sum i (j - 1))]
    fun product i 0 = A.law times_zero [is_number i] [numeral i]
      | product i j = A.follow [A.law times_after [is_number i, is_number (j - 1)] [numeral i, numeral (j - 1)],
          A.in_left Plus (numeral i) (product i (j - 1)), sum (i * (j - 1)) i]
  in
    all "addition, from recursion" A.addition (additions Plus);
    all "laws of addition" A.laws_of_addition (plus_laws Plus);
    all "multiplication, from recursion" A.multiplication (multiplications Plus Times);
    all "laws of multiplication" A.laws_of_multiplication (times_laws Plus Times);
    (* one statement written out, so that the names of the formulas are checked too *)
    test "m * (y + n) = m * y + m * n" (List.nth (A.laws_of_multiplication, 1),
      every ["m", "y", "n"] (Equal (At Times (m, At Plus (y, n)), At Plus (At Times (m, y), At Times (m, n)))));
    test "2 + 2 = 4" (sum 2 2, Equal (At Plus (numeral 2, numeral 2), numeral 4));
    test "2 * 3 = 6" (product 2 3, Equal (At Times (numeral 2, numeral 3), numeral 6))
  end;
val _ = finish ();
