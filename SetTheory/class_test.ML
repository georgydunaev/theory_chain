(* theory_chain/SetTheory/class_test.ML: the program of class_translator.ML on a proof in Stage04 that uses each of the new rules, run directly in ML,
   and the statements of class_correct.ML. Load after translation_tests.ML, class_correct.ML, complete.ML and ../Stage01/kernel_test.ML (check, finish). *)
structure ClassExample =
struct
  open Terms Names CodeNames ProgramNames CheckerNames StageRules RunInML
  structure T = ClassTranslator
  val digits = List.tabulate (List.length stage04_rules, fn k => (T.digits4 k, digits_tree (digits T.width4 k)))
  val run = runner ((T.library_term, T.library_tree) :: digits @ List.map (fn p => (coded p, Program p)) (T.translate_loop :: List.map #2 (tl T.names)))
  fun to (p, q) = with_number (2, [p, q]) fun all (i, p) = with_number (4, [i, p]) fun member (a, b) = with_number (3, [a, b])
  fun letter i = with_number (1, [Number i]) fun class (i, p) = with_number (7, [i, p])
  val (bottom, term) = (Pair_tree (Number 0, Nothing), nil_tree)
  val list = List.foldr cons_tree nil_tree
  fun steps_of steps = steps_tree stage04_rules (List.rev (List.map (fn (n, values) =>
    let val {variables, ...} : rule = List.nth (stage04_rules, n)
    in (n, List.map (fn x => case List.find (fn (y, _) => x = y) values of SOME (_, a) => a | NONE => raise Fail ("no value for " ^ x ^ " in " ^ Int.toString n)) variables) end) steps))
  (* the variables 0, 1, 2 *)
  val [n0, n1, n2] = List.map Number [0, 1, 2]
  val [i, j, k] = List.map letter [0, 1, 2]
  val (b, q) = (bottom, member (i, j))
  val (c, t) = (class (i, q), class (j, bottom))           (* {i | (i in j)}, and the empty class *)
  (* (0 in 1) and the parts of (all 2 ({2 | (0 in 1)} in 0)), with t for 0 *)
  val (r, r') = (member (class (k, q), i), member (class (k, member (t, j)), t))
  val easy = to (b, to (b, b))
  val nothing = list []
  val steps =
    [(57, []), (58, [("i", n0), ("j", n1)]), (59, [("p", b), ("q", q)]), (60, [("i", n0), ("p", to (b, q))]),
     (61, []), (65, [("i", n0)]), (65, [("i", n1)]), (62, [("a", i), ("b", j)]), (63, [("p", b), ("q", q)]), (64, [("i", n0), ("p", q)]), (66, [("i", n0), ("p", q)]),
     (66, [("i", n1), ("p", b)]), (66, [("i", n2), ("p", q)]), (62, [("a", class (k, q)), ("b", i)]),
     (* 2 is not in t, 0 is not in (1 in {0 | (0 in 1)}) and in (all 0 (0 in 1)) *)
     (67, [("i", n2)]), (74, [("i", n2), ("j", n1), ("p", b)]), (72, [("i", n0), ("j", n1)]), (73, [("i", n0), ("p", q)]), (68, [("i", n0), ("a", j), ("b", c)]),
     (70, [("i", n0), ("p", q)]), (69, [("i", n0), ("p", member (j, c)), ("q", all (i, q))]), (71, [("i", n0), ("j", n1), ("p", member (j, c))]),
     (67, [("i", n0)]), (71, [("i", n0), ("j", n0), ("p", b)]), (74, [("i", n0), ("j", n0), ("p", b)]),
     (* t for 0 *)
     (75, [("t", t), ("i", n0), ("k", b), ("p", b)]), (75, [("t", t), ("i", n0), ("k", term), ("p", j)]), (76, [("t", t), ("i", n0)]),
     (77, [("t", t), ("i", n0), ("a", i), ("b", j), ("a'", t), ("b'", j)]), (80, [("t", t), ("i", n0), ("j", n2), ("p", q), ("p'", member (t, j))]),
     (77, [("t", t), ("i", n0), ("a", class (k, q)), ("b", i), ("a'", class (k, member (t, j))), ("b'", t)]),
     (78, [("t", t), ("i", n0), ("p", r), ("q", q), ("p'", r'), ("q'", member (t, j))]),
     (79, [("t", t), ("i", n0), ("j", n2), ("p", r), ("p'", r')]),
     (* lists *)
     (81, []), (82, [("p", q), ("l", nothing)]), (82, [("p", r), ("l", list [q])]), (83, [("p", q), ("l", nothing)]), (84, [("p", q), ("q", r), ("l", list [q])]),
     (85, [("i", n0)]), (86, [("i", n0), ("p", b), ("l", nothing)]), (82, [("p", b), ("l", nothing)]), (87, [("m", list [r, q])]), (88, [("p", q), ("l", nothing), ("m", list [r, q])])]
  val old_proof = [(0, []), (2, [("p", b), ("q", b)]), (2, [("p", b), ("q", to (b, b))]), (22, []), (30, [("l", nothing), ("p", b), ("q", b)]), (59, [("p", b), ("q", b)]), (59, [("p", b), ("q", to (b, b))])]
  fun at l values = ("l", l) :: values
  val proofs =
    [(89, at nothing [("p", easy)]), (90, at (list [q]) [("p", q), ("q", r)]), (91, at nothing [("p", q), ("q", r), ("r", b)]), (92, at nothing [("p", q)]),
     (93, at (list [q]) [("i", n0), ("p", all (k, r)), ("q", all (k, r')), ("a", t)]), (94, at nothing [("i", n0), ("p", member (j, c)), ("q", q)]),
     (95, at (list [q]) [("i", n0), ("p", q), ("k", n2)]), (96, at (list [r, q]) [("p", q)]), (90, at (list [r, q]) [("p", q), ("q", r)]),
     (97, at (list [r, q]) [("p", q), ("q", to (r, q))]), (99, at (list [q]) [("p", r), ("q", q)]), (90, at (list [b]) [("p", q), ("q", r)]), (98, at (list [b]) [("i", n0), ("p", to (q, to (r, q)))]),
     (96, at (list [q]) [("p", q)]), (100, at (list [q]) [("p", q), ("m", list [r, q])])]
  (* the translation, once more in ML *)
  val name = fn n => Pair_tree (Number (8 + n), Nothing)
  fun no p = to (p, b) fun conj (p, q) = no (to (p, no q)) fun both (p, q) = conj (to (p, q), to (q, p)) fun some (i, p) = no (all (i, no p))
  fun formula p = case p of
      Pair_tree (Number 2, Pair_tree (p, q)) => to (formula p, formula q)
    | Pair_tree (Number 3, Pair_tree (a, b)) => some (name 1, conj (is (name 1, a), some (name 2, conj (is (name 2, b), member (name 1, name 2)))))
    | Pair_tree (Number 4, Pair_tree (i, p)) => all (i, formula p) | _ => p
  and is (n, a) = case a of
      Pair_tree (Number 7, Pair_tree (i, p)) => all (i, both (member (i, n), conj (some (name 0, member (i, name 0)), formula p)))
    | _ => all (name 0, both (member (name 0, n), member (name 0, a)))
  fun translated (Pair_tree (Number 20, Pair_tree (l, p))) = SOME (with_number (proved, [list (List.map formula (list_of l)), formula p]))
    | translated (fact as Pair_tree (Number n, _)) = if n < 12 then SOME fact else NONE | translated _ = NONE
end;
val _ =
  let
    open ClassExample
    val everything = steps @ old_proof @ proofs
    fun is_in t ts = List.exists (fn u => t = u) ts
    val missing = ref 0
    (* each step, one after the other: the translation of the steps up to it is correct *)
    val old = steps_of everything
    val new = run (Translator.start (coded T.translate_loop)) old
    val facts = proves stage04_rules old
    val proved_now = proves stage03_rules new handle No_result => []
    val used = List.map #1 everything
    (* the whole program, for a formula without class terms that is proved from no assumptions *)
    fun whole name (steps, p) =
      let
        val steps = steps_of steps
        val facts = proves stage04_rules steps
        val new = run T.translator (Pair_tree (p, steps))
        val proved_now = proves stage03_rules new handle No_result => []
      in check ("class terms: " ^ name ^ ": proved in Stage04") (is_in (with_number (12, [p])) facts andalso is_in (with_number (20, [nothing, p])) facts);
         check ("class terms: " ^ name ^ ": the program gives a correct proof of it in Stage03") (is_in (with_number (proved, [nothing, p])) proved_now) end
    val more = to (q, to (b, q))                           (* its translation is another formula *)
  in
    check "class terms: the example uses each new rule" (List.all (fn k => List.exists (fn n => n = k) used) T.new_rules);
    check "class terms: the translation of the example is a correct proof in Stage03" (not (List.null proved_now));
    check "class terms: nothing is missing in the translation" (List.all (fn t => is_in t proved_now) (List.mapPartial translated facts));
    check "class terms: the formula of the second proof is not its own translation" (formula more <> more);
    whole "an old proof, after all other steps" (everything, easy);
    whole "a formula with a member" (everything @ [(59, [("p", b), ("q", q)]), (59, [("p", q), ("q", to (b, q))]), (90, at nothing [("p", q), ("q", b)])], more)
  end;
(* the statements, written once more without the names of the proof *)
structure ClassStatements =
struct
  local
    open Terms Names CodeNames QuantifierNames ProgramNames ProofNames CheckerNames CorrectNames StageRules
    fun every xs p = List.foldr Forall p xs fun chain ps q = List.foldr Implies q ps
    fun conj ps = case List.rev ps of last :: rest => List.foldl And last rest | [] => Not False
    val [s, facts, p, s1, y1] = List.map Variable ["steps", "facts", "p", "s1", "y1"]
    fun occ (x, l) = In (Ordered (x, l), Listed)
    val program = coded ClassTranslator.translator
    val hyps = [Set s, Set facts, Set p, In (Ordered (s, facts), CorrectSteps stage04_rules), occ (Ordered (number 12, p), facts), occ (Ordered (number 20, Ordered (Nil, p)), facts)]
    val there = occ (Ordered (number 8, Ordered (Nil, p)), y1)
  in
    (* if a correct proof in Stage04 proves p from no assumptions, and that p is a formula without class terms, then the program gives a correct
       proof in Stage03 that proves p from no assumptions *)
    val correct = every ["steps", "facts", "p"] (chain hyps
      (Exists ("s1", Exists ("y1", conj [Set s1, Set y1, In (Ordered (s1, y1), CorrectSteps stage03_rules), In (Triple (program, Ordered (p, s), s1), Results), there]))))
    (* and the checker for Stage03 accepts it *)
    val accepted = every ["steps", "facts", "p"] (chain hyps
      (Exists ("s1", Exists ("y1", conj [Set s1, Set y1, In (Triple (program, Ordered (p, s), s1), Results), In (Triple (coded (checker stage03_rules), s1, y1), Results), there]))))
  end
end;
structure CC = ClassCorrect (structure Before = Stage03 structure S = Stage04 val definitions = []);
structure CA = CompleteChecker (structure Before = Stage03 structure S = Stage04 val definitions = []);
val _ =
  let
    open Stage04
    (* the proof has other names for the bound variables *)
    fun test name th p = check ("class terms: " ^ name) (List.null (assumptions th) andalso statement (CC.is p th) = p)
  in
    test "for each correct proof in Stage04 of a formula without class terms it gives a correct proof of it in Stage03" CC.translator_correct ClassStatements.correct;
    test "the checker for Stage03 accepts the translation, and it proves the same formula" (CC.theorems_kept (CA.accepted_law StageRules.stage03_rules)) ClassStatements.accepted;
    finish ()
  end;
