(* theory_chain/SetTheory/exchange_translator.ML: a program that turns proofs in Stage03 into proofs in Stage02. Load after translator.ML.
   Definitions only: the program does what it should by exchange_correct.ML. This is the second part of 4.1 in ../STEPS.txt.

   The rules of Stage03 are those of Stage02 with the same numbers, and seven more: 50 to 55 say what is x with some i replaced by j, and
   56 is the law of Leibniz: ((i = j) -> (x -> y)), where (i = j) is the formula (all k ((k in i) iff (k in j))). The program copies the
   steps with the old rules and leaves out 50 to 55. For 56 it proves (x -> y) and (y -> x) from the list with the one formula (i = j), by
   recursion over x and y. The proof on paper is in ../Stage03/THEOREM.md. *)
structure ExchangeTranslator =
struct
  local
    open Terms Names CodeNames ProgramNames CheckerNames Translator
    val [l, i, j, k, a, b, c, d, p, q, p', q', x, y] = List.map X ["l", "i", "j", "k", "a", "b", "c", "d", "p", "q", "p'", "q'", "x", "y"]
    val nil_list = C (5, none)
    fun list l = fact StageRules.list [l]
    fun member (a, b) = C (3, D (a, b)) fun no p = to (p, bottom)
    fun conj (p, q) = no (to (p, no q)) fun both (p, q) = conj (to (p, q), to (q, p))
    fun inner k (i, j) = both (member (k, i), member (k, j))
    fun turn f x y = f y x
    (* rules and parts for the list l *)
    fun weakening l (p, q) = rule 30 [("l", l), ("p", p), ("q", q)]                (* (p -> (q -> p)) *)
    fun mp l (p, q) = rule 36 [("l", l), ("p", p), ("q", q)]
    fun not_not l p = [rule 32 [("l", l), ("p", p)], mp l (no (no p), p)]           (* from (not (not p)): p *)
    fun lifted l (p, q) = use_part lift [("l", l), ("p", p), ("q", q)]
    fun mp_under l (p, q, r) = use_part under [("l", l), ("p", p), ("q", q), ("r", r)]
    fun followed l (p, q, r) = use_part follow [("l", l), ("p", p), ("q", q), ("r", r)]
    fun identical l p = use_part identity [("l", l), ("p", p)]
    fun compose l (p, q) (p', q') = use_part composed [("l", l), ("p", p), ("q", q), ("p'", p'), ("q'", q')]
    fun mono l i (p, q) = use_through monotone [("l", l), ("i", i), ("p", p), ("q", q)]
    (* p[t/x], and the steps for this and for: t is free for x in p. Two variables with different names must be different *)
    fun put_in (t, x) p =
      let val here = [("i", x), ("j", t)]
          fun moved a = if a = x then t else a
      in case p of
           C (0, _) => (p, [rule 9 here, rule 14 here])
         | C (3, D (a, b)) =>
             let val (n, more) = case (a = x, b = x) of (true, true) => (15, []) | (true, false) => (16, [("b", b)])
                   | (false, true) => (17, [("a", a)]) | _ => (18, [("a", a), ("b", b)])
             in (member (moved a, moved b), [rule 10 (("a", a) :: ("b", b) :: here), rule n (more @ here)]) end
         | C (2, D (p, q)) =>
             let val ((p', one), (q', two)) = (put_in (t, x) p, put_in (t, x) q)
                 val here = ("p", p) :: ("q", q) :: here
             in (to (p', q'), one @ two @ [rule 11 here, rule 19 (("p'", p') :: ("q'", q') :: here)]) end
         | C (4, D (k, p)) =>
             let val _ = if k = x orelse k = t then raise Fail "ExchangeTranslator: put_in" else ()
                 val (p', one) = put_in (t, x) p
                 val here = ("k", k) :: ("p", p) :: here
             in (all (k, p'), one @ [rule 13 here, rule 21 (("p'", p') :: here)]) end
         | _ => raise Fail "ExchangeTranslator: put_in" end
    (* from (all x p): p[t/x] *)
    fun instance l (x, p) t =
      let val (p', steps) = put_in (t, x) p
      in (p', steps @ [rule 33 [("l", l), ("i", x), ("j", t), ("p", p), ("q", p')], mp l (all (x, p), p')]) end
    (* x is not free in p *)
    fun not_free_in x p =
      case p of
        C (0, _) => [rule 4 [("i", x)]]
      | C (3, D (a, b)) => [rule 5 [("i", x), ("j", a), ("k", b)]]
      | C (2, D (p, q)) => not_free_in x p @ not_free_in x q @ [rule 6 [("i", x), ("p", p), ("q", q)]]
      | C (4, D (k, p)) => if k = x then [rule 7 [("i", x), ("p", p)]] else not_free_in x p @ [rule 8 [("i", x), ("j", k), ("p", p)]]
      | _ => raise Fail "ExchangeTranslator: not_free_in"
    fun formulas ps = List.map is_formula ps
  in
    fun same k (i, j) = all (k, inner k (i, j))
    (* ---- parts without recursion ---- *)
    (* from (p and q): p, and q. From p and q: (p and q) *)
    val first = part "ex.first" ["l", "p", "q"] (list l :: formulas [p, q] @ [proves l (conj (p, q))]) [proves l p]
      ([weakening l (bottom, q), identical l p, compose l (p, bottom) (p, no q), followed l (no p, to (p, no q), bottom)] @ not_not l p)
    val second = part "ex.second" ["l", "p", "q"] (list l :: formulas [p, q] @ [proves l (conj (p, q))]) [proves l q]
      ([weakening l (no q, p), followed l (no q, to (p, no q), bottom)] @ not_not l q)
    val join = part "ex.join" ["l", "p", "q"] (list l :: formulas [p, q] @ [proves l p, proves l q]) [proves l (conj (p, q))]
      let val a = to (p, no q)
      in [lifted l (a, p), identical l a, mp_under l (a, p, no q), lifted l (a, q), mp_under l (a, q, bottom)] end
    fun two_ways l (p, q) = [proves l (to (p, q)), proves l (to (q, p))]
    (* from (i = j): ((c in i) -> (c in j)) and back. k is neither i nor j *)
    fun use_both part l (p, q) = use_part part [("l", l), ("p", to (p, q)), ("q", to (q, p))]
    val right = part "ex.right" ["l", "i", "j", "k", "c"] [list l, proves l (same k (i, j))]
      (formulas [member (c, i), member (c, j)] @ two_ways l (member (c, i), member (c, j)))
      let val (_, steps) = instance l (k, inner k (i, j)) c
          val sides = (member (c, i), member (c, j))
      in steps @ [use_both first l sides, use_both second l sides] end
    fun use_right l (i, j, k, c) = use_part right [("l", l), ("i", i), ("j", j), ("k", k), ("c", c)]
    (* from (i = j): (j = i), if k is free in no formula of l *)
    val turned = part "ex.turned" ["l", "i", "j", "k"] [list l, proves l (same k (i, j)), fact StageRules.free_in_none [k, l]] [proves l (same k (j, i))]
      [use_right l (i, j, k, k), use_both join l (member (k, j), member (k, i)), rule 37 [("l", l), ("i", k), ("p", inner k (j, i))]]
    (* from (i = j): ((i in c) -> (j in c)), by the axiom of extensionality for a, b, d. These are different, and none is i, j or k.
       [WHY] In four parts, because the time for the proof about a list of commands grows faster than its length *)
    fun for_d (i, j) = all (d, to (member (i, d), member (j, d)))
    fun for_b (i, b) = to (same k (i, b), for_d (i, b))
    val (axiom_1, axiom_2) = (all (a, all (b, for_b (a, b))), all (b, for_b (i, b)))
    fun put_part name xs from (x, p) t result =
      let val whole = all (x, p)
          val (p', steps) = instance l (x, p) t
      in if p' <> result then raise Fail name else
         part name xs [list l, is_formula whole, from whole] [is_formula p', proves l p'] steps end
    val equal_1 = part "ex.equal1" ["l", "k", "a", "b", "d"] [list l] [is_formula axiom_1, proves l axiom_1]
      [rule 41 [("a", a), ("b", b), ("c", d), ("k", k)], rule 40 [("l", l), ("p", axiom_1)], formula axiom_1]
    val equal_2 = put_part "ex.equal2" ["l", "i", "k", "a", "b", "d"] (proves l) (a, all (b, for_b (a, b))) i axiom_2
    val equal_3 = put_part "ex.equal3" ["l", "i", "j", "k", "b", "d"] (proves l) (b, for_b (i, b)) j (for_b (i, j))
    val equal_4 = put_part "ex.equal4" ["l", "i", "j", "c", "d"] (proves l) (d, to (member (i, d), member (j, d))) c (to (member (i, c), member (j, c)))
    val equal = part "ex.equal" ["l", "i", "j", "k", "c", "a", "b", "d"] [list l, proves l (same k (i, j))]
      (formulas [member (i, c), member (j, c)] @ [proves l (to (member (i, c), member (j, c)))])
      let fun values xs = List.map (fn x => (x, X x)) xs
      in [use_part equal_1 (values ["l", "k", "a", "b", "d"]), use_part equal_2 (values ["l", "i", "k", "a", "b", "d"]),
          use_part equal_3 (values ["l", "i", "j", "k", "b", "d"]), mp l (same k (i, j), for_d (i, j)),
          use_part equal_4 (values ["l", "i", "j", "c", "d"]), formula (member (i, c)), formula (member (j, c))] end
    (* the same without a, b, d. The program finds them: each is (n, m) for a number n of its own and m from 0 to 3 *)
    val left_spec : part = {name = "ex.left", env = tuple [l, i, j, k, c], needs = [list l, proves l (same k (i, j))],
      makes = formulas [member (i, c), member (j, c)] @ [proves l (to (member (i, c), member (j, c)))], commands = []}
    fun candidate n m = QuantifierNames.Ordered (number n, number m)
    (* input (i, (j, k)): a candidate that is none of them. Each step takes the next candidate if the one so far is one of them *)
    fun fresh_program n =
      let
        val (e, now) = (Fst, Snd)
        fun step m =
          let val next = Const (candidate n m)
              val [i, j, k] = [Seq (e, Fst), Seq (e, Seq (Snd, Fst)), Seq (e, Seq (Snd, Snd))]
          in Both (e, If (now, i, next, If (now, j, next, If (now, k, next, now)))) end
      in Seq (Both (Input, Const (candidate n 0)), Seq (step 1, Seq (step 2, Seq (step 3, Snd)))) end
    val fresh_names = ["ex.a", "ex.b", "ex.d"]
    fun left_program fresh equal =
      let
        val place = place_in (#env left_spec)
        val here = Both (place "i", Both (place "j", place "k"))
        fun all [p] = p | all (p :: ps) = Both (p, all ps) | all [] = raise Fail "left_program"
      in Seq (Both (all (List.map place ["l", "i", "j", "k", "c"] @ List.map (fn f => Seq (here, f)) fresh), Snd), equal) end

    (* ---- the recursion: input (self, ((i, (j, k)), (x, y))), where y is x with some i replaced by j. m: the list with the one formula
       (i = j). A proof of (x -> y) and (y -> x) from m ---- *)
    val exchange_name = "ex.exchange"
    val m = C (6, D (same k (i, j), nil_list))
    (* [WHY] Three programs are used at more than one place. They are large terms, so they are a part of the input, and each is written only
       once. program: X in the recursion, where they are variables, and a constant for the first input *)
    val through = [#name left_spec, #name right, #name monotone]
    fun here program = List.foldr (fn (name, a) => D (program name, a)) (D (i, D (j, k))) through
    val constant = K o Variable
    val exchange_needs = [list m, is_formula (same k (i, j)), proves m (same k (i, j)), proves m (same k (j, i))]
    fun exchange_makes (x, y) = [is_formula x, is_formula y] @ two_ways m (x, y)
    fun exchange_env program (x, y) = D (program exchange_name, D (here program, D (x, y)))
    val exchange_spec : part = {name = exchange_name, env = exchange_env constant (x, y), needs = exchange_needs,
      makes = exchange_makes (x, y), commands = []}
    local
      fun exchange_part name (x, y) steps : part =
        let
          val {known, commands} = List.foldl (fn (step, script) => step script) {known = exchange_needs, commands = []} steps
          val makes = exchange_makes (x, y)
          val _ = if List.all (fn p => List.exists (fn q => p = q) known) makes then () else raise Fail name
        in {name = name, env = exchange_env X (x, y), needs = exchange_needs, makes = makes, commands = List.rev commands} end
      fun exchanged (p, p') ({known, commands} : script) : script =
        {known = exchange_makes (p, p') @ known, commands = Again (exchange_name, D (here X, D (p, p'))) :: commands}
      fun left_of_m (i, j, k, c) = use_through left_spec [("l", m), ("i", i), ("j", j), ("k", k), ("c", c)]
      fun right_of_m (i, j, k, c) = use_through right [("l", m), ("i", i), ("j", j), ("k", k), ("c", c)]
      val (left_c, left_i) = (left_of_m (i, j, k, c), left_of_m (i, j, k, i))
      val (back_c, back_i) = (left_of_m (j, i, k, c), left_of_m (j, i, k, i))
      (* c is free in no formula of m *)
      fun none_free c = not_free_in c (same k (i, j)) @ [rule 26 [("i", c)], rule 27 [("i", c), ("p", same k (i, j)), ("l", nil_list)]]
      fun for_all c = none_free c @ [exchanged (p, p'), formula (all (c, p)), formula (all (c, p')), mono m c (p, p'), mono m c (p', p)]
    in
      val none_free = none_free
      (* here nothing says that p is a formula: the program for i and p writes this too, for any i *)
      val exchange_same = exchange_part "ex.r0" (p, p)
        [fn {known, commands} => {known = is_formula p :: known, commands = Call (Any (Variable self_name), D (K (Variable self_name), D (i, p))) :: commands},
         identical m p]
      val exchange_left = exchange_part "ex.r1" (member (i, c), member (j, c)) [left_c, back_c]
      val exchange_right = exchange_part "ex.r2" (member (c, i), member (c, j)) [right_of_m (i, j, k, c)]
      val exchange_both = exchange_part "ex.r3" (member (i, i), member (j, j))
        let val (one, two, three) = (member (i, i), member (j, i), member (j, j))
        in [left_i, back_i, right_of_m (i, j, k, j), followed m (one, two, three), followed m (three, two, one)] end
      val exchange_to = exchange_part "ex.r4" (to (p, q), to (p', q')) [exchanged (p, p'), exchanged (q, q'),
        formula (to (p, q)), formula (to (p', q')), compose m (p, q) (p', q'), compose m (p', q') (p, q)]
      val exchange_all_k = exchange_part "ex.r5" (all (k, p), all (k, p')) (for_all k)
      val exchange_all_c = exchange_part "ex.r6" (all (c, p), all (c, p')) (for_all c)
      val exchange_parts = [exchange_same, exchange_left, exchange_right, exchange_both, exchange_to, exchange_all_k, exchange_all_c]
    end
    fun exchange_program branch =
      let
        val (k, x, y) = (place_in (exchange_env X (x, y)) "k", Seq (second_part, Fst), Seq (second_part, Snd))
        val [b0, b1, b2, b3, b4, b5, b6] = List.map branch exchange_parts
        fun is n (yes, no) = If (kind_of x, Const (number n), yes, no)
      in If (x, y, b0, is 2 (b4, is 4 (If (left_of x, k, b5, b6),
           If (right_of x, right_of y, b1, If (left_of x, left_of y, b2, b3))))) end
    (* ---- the law of Leibniz for the list l ---- *)
    val leibniz_rule = 56
    val leibniz = part "ex.leibniz" (#variables (List.nth (StageRules.stage03_rules, leibniz_rule))) [list l]
      [proves l (to (same k (i, j), to (p, p')))]
      let val (s, inside) = (same k (i, j), to (p, p'))
          val e = to (s, inside)
      in [rule 22 [], formula s, rule 23 [("p", s), ("l", nil_list)], rule 24 [("p", s), ("l", nil_list)], rule 35 [("l", m), ("p", s)]] @ none_free k @
        [use_part turned [("l", m), ("i", i), ("j", j), ("k", k)], use_part exchange_spec [("i", i), ("j", j), ("k", k), ("x", p), ("y", p')],
         formula inside, rule 38 [("l", nil_list), ("p", s), ("q", inside)], rule 28 [("m", l)], rule 39 [("l", nil_list), ("m", l), ("p", e)]] end
    (* ---- one step ((digits, values), s), where s are the translated steps so far ---- *)
    val dropped_rules = [50, 51, 52, 53, 54, 55]
    fun step_program digits_of leibniz =
      let fun is (k, yes) no = If (Seq (Fst, Fst), Const (digits_of k), yes, no)
          val copy = Both (Const (number 6), Input)
      in is (leibniz_rule, Seq (Both (Seq (Fst, Snd), Snd), leibniz)) (List.foldr (fn (k, no) => is (k, Snd) no) copy dropped_rules) end

    (* ---- the programs without names ---- *)
    val basic_parts = [first, second, join, right, turned, equal_1, equal_2, equal_3, equal_4]   (* each uses only those before it, and those of translator.ML *)
    val names =
      let
        fun add (name, program) names = (name, named names program) :: names
        fun add_part (p : part, names) = add (#name p, program_of p) names
        val names = List.filter (fn (x, _) => x <> replace_name) Translator.names
        val names = List.foldl add_part names (basic_parts @ [equal])
        val names = List.foldl (fn ((x, n), names) => add (x, fresh_program n) names) names (ListPair.zip (fresh_names, [0, 1, 2]))
        val names = add (#name left_spec, left_program (List.map (Any o Variable) fresh_names) (Any (Variable (#name equal)))) names
        val names = add (exchange_name, exchange_program program_of) names
      in add_part (leibniz, names) end
    val translate_step = named names (step_program digits_term (Any (Variable (#name leibniz))))
    val translator = start (coded (translate_loop translate_step))
  end
end;
