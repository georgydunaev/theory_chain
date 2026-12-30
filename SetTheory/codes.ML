(* theory_chain/SetTheory/codes.ML: codes of formulas, proved in Stage04. Load after numbers.ML. Untrusted: each step is made
   by S.

   A formula is modelled by a set, its code: a pair of a number, which says what kind of formula it is, and its parts. The
   codes have the shape of the formulas in ../Stage00/kernel.ML. Codes with different numbers are different, and equal codes
   have equal parts, so each code can be read in only one way. *)
structure CodeNames =
struct
  local
    open Terms Names Symbols
    fun new_number 0 = NumberNames.zero | new_number i = NumberNames.after (new_number (i - 1))
    (* [WHY] These terms are needed all the time, so the small ones are made only once *)
    val small_numbers = Vector.tabulate (128, new_number)
    fun number i = if i < 128 then Vector.sub (small_numbers, i) else new_number i
    val (i, j, p, q) = (Variable "i", Variable "j", Variable "p", Variable "q")
    fun code name xs kind parts = symbol name xs (Ordered (number kind, parts))
    val falsum = code "falsum" [] 0 EmptyClass
    val letter = code "letter" ["i"] 1 i
    val to = code "to" ["p", "q"] 2 (Ordered (p, q))
    val member = code "member" ["i", "j"] 3 (Ordered (i, j))
    val all = code "all" ["i", "p"] 4 (Ordered (i, p))
    val empty = code "nil" [] 5 EmptyClass
    val cons = code "cons" ["p", "l"] 6 (Ordered (p, Variable "l"))
    val abstract = code "abstract" ["i", "p"] 7 (Ordered (i, p))
  in
    val Bottom = falsum []                                   (* the code of _|_ *)
    fun Letter i = letter [i]                                (* a propositional letter *)
    fun To (p, q) = to [p, q]                                (* the code of (p -> q) *)
    fun Member (i, j) = member [i, j]                        (* the code of (i in j) *)
    fun All (i, p) = all [i, p]                              (* the code of (all i p) *)
    val Nil = empty []                                       (* the empty list *)
    fun Cons (p, l) = cons [p, l]                            (* the list l with p in front *)
    fun Abstract (i, p) = abstract [i, p]                    (* the code of the class term {i | p} *)
    fun Negation p = To (p, Bottom)
    (* name, variables, the code, its number and its parts *)
    val kinds = [("_|_", [], Bottom, 0, EmptyClass), ("letter", ["i"], Letter i, 1, i),
      ("->", ["p", "q"], To (p, q), 2, Ordered (p, q)), ("in", ["i", "j"], Member (i, j), 3, Ordered (i, j)),
      ("all", ["i", "p"], All (i, p), 4, Ordered (i, p)), ("nil", [], Nil, 5, EmptyClass),
      ("cons", ["p", "l"], Cons (p, Variable "l"), 6, Ordered (p, Variable "l")),
      ("class", ["i", "p"], Abstract (i, p), 7, Ordered (i, p))]
    val kind_number = number

    (* the propositional formulas with letters from the class w *)
    fun formula_clauses w : Clauses.clause list =
      [{variables = [], side = Not False, premises = [], result = Bottom},
       {variables = ["i"], side = In (i, w), premises = [], result = Letter i},
       {variables = ["p", "q"], side = Not False, premises = [p, q], result = To (p, q)}]
    local val formulas = symbol "formulas" ["w"] (Clauses.Least (formula_clauses (Variable "w")))
    in fun Formulas w = formulas [w] end
  end
end;

functor Codes (structure Before : STAGE03 structure S : STAGE04 where type stage03 = Before.theorem
               val definitions : Kernel.theorem list) :
sig
  (* for each kind of code, in the order of CodeNames.kinds: (for all variables, if they are sets, then the code is a set) *)
  val sets : S.theorem list
  (* for the kinds with variables: codes of sets that are equal have equal parts. The variables of the second are x', y' *)
  val equal_parts : (string * S.theorem) list
  (* for each two kinds: codes of sets are different *)
  val different : (string * S.theorem) list
  (* w: the formulas are closed under the clauses *)
  val formulas_closed : S.theorem list
  (* w: Clauses.hypotheses (Formulas w) (formula_clauses w) *)
  val formulas_defined : S.theorem list
  (* w, p, q: if p and q are sets and (p -> q) is a formula, then p and q are formulas *)
  val parts_of_to : S.theorem
  (* the number of a kind of code is a set, and the numbers i < j are different *)
  val number_set : int -> S.theorem
  val less : int * int -> S.theorem
end =
struct
  structure M = Numbers (structure Before = Before structure S = S val definitions = definitions)
  open Terms S M.Tools.Rules M.Tools Names CodeNames
  fun is p th = Q.replace [] th p
  val v = Variable
  fun is_number i = In (kind_number i, NumberNames.Numbers)
  (* the theorems that were made before are kept, so each number needs one step *)
  fun kept find make i =
    case List.find (fn (j, _) => j = i) (!find) of
      SOME (_, th) => th | NONE => let val th = make i in find := (i, th) :: !find; th end
  val (numbers_kept, less_kept) = (ref [] : (int * theorem) list ref, ref [] : ((int * int) * theorem) list ref)
  fun number_in i = kept numbers_kept number_in' i
  and number_in' 0 = M.zero_is_number
    | number_in' i = use (number_in (i - 1)) (at [kind_number (i - 1)] M.after_is_number (Implies (is_number (i - 1), is_number i)))
  fun number_set i = N.element_is_set (number_in i)
  fun not_equal (i, j) = Not (Equal (kind_number i, kind_number j))
  (* the numbers i < j are different *)
  fun less ij = kept less_kept less' ij
  and less' (0, j) =
        let val e = Equal (kind_number 0, kind_number j)
            val not_zero = at [kind_number (j - 1)] M.after_is_not_zero (Implies (is_number (j - 1), not_equal (j, 0)))
        in by [discharge e (Q.symmetric (assume e)), not_zero, number_in (j - 1)] (not_equal (0, j)) end
    | less' (i, j) =
        by [at [kind_number (i - 1), kind_number (j - 1)] M.after_injective (chain [is_number (i - 1), is_number (j - 1),
              Equal (kind_number i, kind_number j)] (Equal (kind_number (i - 1), kind_number (j - 1)))),
            number_in (i - 1), number_in (j - 1), less (i - 1, j - 1)] (not_equal (i, j))

  (* the parts of a code are a set: for (p, q), if p and q are sets *)
  fun parts_set (_, xs, _, _, parts) =
    let val known = List.map (fn x => assume (Set (v x))) xs
    in case xs of
         [] => N.empty_is_set
       | [_] => hd known
       | [x, y] => is (Set parts) (by (N.ordered_is_set (v x, v y) :: known) (Set (Ordered (v x, v y))))
       | _ => raise Fail "parts_set"
    end
  fun sets_of xs = List.map (fn x => Set (v x)) xs
  val sets = List.map (fn kind as (_, xs, code, i, parts) =>
    close xs (given (sets_of xs) (is (Set code) (by [N.ordered_is_set (kind_number i, parts), number_set i, parts_set kind]
      (Set (Ordered (kind_number i, parts))))))) kinds

  (* the same code with the variables x', y' *)
  fun primed (name, xs, code, i, parts) =
    let fun put t = List.foldl (fn (x, t) => substitute_in_term (v (x ^ "'"), x, t)) t xs
    in (name, List.map (fn x => x ^ "'") xs, put code, i, put parts) end
  (* the numbers and the parts of equal codes are equal *)
  fun compared (one as (_, _, c, i, s)) (two as (_, _, d, j, t)) =
    let
      val e = assume (Equal (c, d))
      val pairs = Q.replace [] e (Equal (Ordered (kind_number i, s), Ordered (kind_number j, t)))
      val law = at [kind_number i, s, kind_number j, t] M.X.ordered_equal (chain [Set (kind_number i), Set s, Set (kind_number j), Set t,
        Equal (Ordered (kind_number i, s), Ordered (kind_number j, t))] (And (Equal (kind_number i, kind_number j), Equal (s, t))))
    in by [law, pairs, number_set i, number_set j, parts_set one, parts_set two] (And (Equal (kind_number i, kind_number j), Equal (s, t))) end
  val equal_parts = List.mapPartial (fn kind as (name, xs, code, _, parts) =>
    let
      val other as (_, ys, code', _, parts') = primed kind
      val same = and_right (compared kind other)
      val hyps = sets_of xs @ sets_of ys @ [Equal (code, code')]
      fun result th = SOME (name, close (xs @ ys) (given hyps th))
    in case (xs, ys) of
         ([], _) => NONE
       | ([_], _) => result same
       | ([x, y], [x', y']) =>
           let val law = at [v x, v y, v x', v y'] M.X.ordered_equal (chain (sets_of (xs @ ys) @ [Equal (Ordered (v x, v y), Ordered (v x', v y'))])
                           (And (Equal (v x, v x'), Equal (v y, v y'))))
           in result (by (law :: is (Equal (Ordered (v x, v y), Ordered (v x', v y'))) same :: List.map assume (sets_of (xs @ ys)))
                (And (Equal (v x, v x'), Equal (v y, v y')))) end
       | _ => raise Fail "equal_parts"
    end) kinds
  fun differ (one as (name, xs, c, i, _), kind) =
    let val two as (name', ys, d, j, _) = primed kind
    in (name ^ " and " ^ name', close (xs @ ys) (given (sets_of xs @ sets_of ys) (by [less (i, j), discharge (Equal (c, d)) (compared one two)]
         (Not (Equal (c, d)))))) end
  fun pairs [] = [] | pairs (k :: ks) = List.map (fn l => (k, l)) ks @ pairs ks
  val different = List.map differ (pairs kinds)

  (* ---- the propositional formulas ---- *)
  val w = v "w"
  val formulas = Formulas w
  val formulas_defined = List.map (generalisation "w") (M.I.defined formulas (formula_clauses w))
  val formulas_closed = List.take (formulas_defined, List.length (formula_clauses w))
  val parts_of_to =
    let
      val f = v "f"
      val {cases, ...} = M.I.assumed f (formula_clauses w)
      val (p, q, code) = (v "p", v "q", To (v "p", v "q"))
      val known = List.map assume [Set p, Set q, In (code, f)]
      val goal = And (In (p, f), In (q, f))
      val either = use (List.nth (known, 2)) (values (cases ()) [code])
      fun found name = #2 (valOf (List.find (fn (n, _) => n = name) (different @ equal_parts)))
      (* each case with its own variables, which are letters *)
      val one = And (Not False, And (Set Bottom, Equal (code, Bottom)))
      val i = v "i"
      fun two i = And (In (i, w), And (Set (Letter i), Equal (code, Letter i)))
      val (p', q') = (v "p'", v "q'")
      val three = And (Not False, And (In (p', f), And (In (q', f), And (Set (To (p', q')), Equal (code, To (p', q'))))))
      val either = is (Or (one, Or (Exists ("i", two i), Exists ("p'", Exists ("q'", three))))) either
      fun turned (s, t) = discharge (Equal (s, t)) (Q.symmetric (assume (Equal (s, t))))
      val first = by (values (found "_|_ and ->") [p, q] :: turned (code, Bottom) :: known) (Not one)
      val second = discharge (Exists ("i", two i)) (take "i" (assume (Exists ("i", two i))) (fn h =>
        by (values (found "letter and ->") [i, p, q] :: turned (code, Letter i) :: h :: discharge (In (i, w)) (N.element_is_set (assume (In (i, w)))) :: known) goal))
      val third = discharge (Exists ("p'", Exists ("q'", three))) (take "p'" (assume (Exists ("p'", Exists ("q'", three)))) (fn h => take "q'" h (fn h =>
        let
          fun set t = discharge (In (t, f)) (N.element_is_set (assume (In (t, f))))
          val equal = by (h :: set p' :: set q' :: values (found "->") [p, q, p', q'] :: known) (And (Equal (p, p'), Equal (q, q')))
        in and_intro (Q.replace [and_left equal] (by [h] (In (p', f))) (In (p, f))) (Q.replace [and_right equal] (by [h] (In (q', f))) (In (q, f))) end)))
      val th = by [either, first, second, third] goal
      val hyps = Clauses.hypotheses f (formula_clauses w)
      val th = values (close ["f", "w", "p", "q"] (given (hyps @ [Set p, Set q, In (code, f)]) th)) [formulas, w, p, q]
      (* the hypotheses for the class of formulas *)
      fun without [] th = th
        | without (h :: hs) th = (case statement th of Implies (p, _) => without hs (use (is p h) th) | _ => raise Fail "parts_of_to")
    in close ["w", "p", "q"] (without (List.map (all_elim w) formulas_defined) th) end
end;
