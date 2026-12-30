(* theory_chain/SetTheory/deduction_test.ML: the program of deduction_translator.ML on small proofs, run directly in ML, and the statements of
   deduction_correct.ML. Load after translation_tests.ML, deduction_correct.ML, complete.ML and ../Stage01/kernel_test.ML (check, finish). *)
structure DeductionExample =
struct
  open Terms Names CodeNames ProgramNames CheckerNames StageRules RunInML
  structure D = DeductionTranslator
  val loop = Translator.translate_loop D.translate_step
  val run = runner (List.map (fn p => (coded p, Program p)) (loop :: List.map #2 D.names))
  fun to (p, q) = with_number (2, [p, q]) fun all (i, p) = with_number (4, [i, p]) fun member (a, b) = with_number (3, [a, b])
  val bottom = Pair_tree (Number 0, Nothing)
  val [i, j, k] = List.map Number [0, 1, 2]
  val list = List.foldr cons_tree nil_tree
  (* (l => p) *)
  fun implies ([], p) = p | implies (d :: l, p) = implies (l, to (d, p))
  fun theorem p = with_number (Stage00Rules.theorem, [p])
  fun steps_of steps = steps_tree stage01_rules (List.rev (List.map (fn (n, values) =>
    let val {variables, ...} : rule = List.nth (stage01_rules, n)
    in (n, List.map (fn x => #2 (valOf (List.find (fn (y, _) => x = y) values))) variables) end) steps))
  (* the translation of what a fact says: a sequent is a chain of implications, and nothing is left of the facts about lists *)
  fun translated (Pair_tree (Number 8, Pair_tree (l, p))) = SOME (theorem (implies (list_of l, p)))
    | translated (fact as Pair_tree (Number n, _)) = if n < 4 orelse n = 9 then SOME fact else NONE
    | translated _ = NONE
  fun test name (steps, (l, p)) =
    let
      val old = steps_of steps
      val facts = proves stage01_rules old
      val new = run D.translator old
      val proved_now = proves Stage00Rules.stage00_rules new handle No_result => []
      fun is_in t ts = List.exists (fn u => t = u) ts
    in check ("deduction: " ^ name ^ ": correct in Stage01") (is_in (with_number (proved, [list l, p])) facts);
       check ("deduction: " ^ name ^ ": the translation is a correct proof in Stage00") (is_in (theorem (implies (l, p))) proved_now);
       check ("deduction: " ^ name ^ ": nothing is missing in the translation") (List.all (fn t => is_in t proved_now) (List.mapPartial translated facts))
    end
  (* the first steps: p and q are formulas, i is not free in q, and the list (p, q) and what follows for it *)
  val (p, q) = (member (i, j), member (j, k))
  val ps = [("p", p), ("q", q)]
  val (l0, l1, l2) = (list [], list [q], list [p, q])
  val base = [(1, [("i", i), ("j", j)]), (1, [("i", j), ("j", k)]), (22, []), (23, [("p", q), ("l", l0)]), (23, [("p", p), ("l", l1)]),
    (24, [("p", q), ("l", l0)]), (24, [("p", p), ("l", l1)]), (25, [("p", q), ("l", l1), ("q", p)])]
end;
val _ =
  let open DeductionExample
      fun at l values = ("l", l) :: values
      val second = base @ [(35, [("p", q), ("l", l2)])]
      val absent = second @ [(5, [("i", i), ("j", j), ("k", k)]), (26, [("i", i)]), (27, [("i", i), ("p", q), ("l", l0)]), (35, [("p", q), ("l", l1)])]
      val moved = member (k, j)                            (* p[k/i] *)
  in
    test "the second assumption" (second, ([p, q], q));
    test "the logical axioms and modus ponens" (base @
      [(30, at l2 ps), (31, at l2 [("p", p), ("q", q), ("r", p)]), (32, at l2 [("p", p)]), (35, [("p", p), ("l", l2)]),
       (2, [("p", q), ("q", p)]), (36, at l2 [("p", p), ("q", to (q, p))])], ([p, q], to (q, p)));
    test "generalisation" (absent @ [(37, at l1 [("i", i), ("p", q)])], ([q], all (i, q)));
    test "the axioms with a quantifier" (absent @
      [(10, [("j", k), ("i", i), ("a", i), ("b", j)]), (16, [("j", k), ("i", i), ("b", j)]), (33, at l1 [("i", i), ("j", k), ("p", p), ("q", moved)]),
       (34, at l2 [("i", i), ("p", q), ("q", p)])], ([q], to (all (i, p), moved)));
    test "an assumption becomes a premise" (second @ [(38, at l1 ps)], ([q], to (p, q)));
    test "more assumptions" (absent @ [(28, [("m", l2)]), (29, [("p", q), ("m", l2), ("l", l0)]), (39, [("m", l2), ("p", q), ("l", l1)])], ([p, q], q));
    let val no_member = (44, [("e", i), ("k", j), ("i", k)])
        val steps = base @ [no_member]
        val axiom = case List.find (fn Pair_tree (Number 9, _) => true | _ => false) (proves StageRules.stage01_rules (steps_of steps)) of
            SOME (Pair_tree (_, p)) => p | _ => raise No_result
    in test "an axiom of set theory" (steps @ [(40, at l2 [("p", axiom)])], ([p, q], axiom)) end
  end;
(* the statements, written once more without the names of the proof *)
structure DeductionStatements =
struct
  local
    open Terms Names CodeNames QuantifierNames ProgramNames ProofNames CheckerNames CorrectNames StageRules Stage00Rules
    fun every xs p = List.foldr Forall p xs fun chain ps q = List.foldr Implies q ps
    fun conj ps = case List.rev ps of last :: rest => List.foldl And last rest | [] => Not False
    val [s, facts, l, p, z, s1, y1] = List.map Variable ["steps", "facts", "l", "p", "z", "s1", "y1"]
    fun occ (x, l) = In (Ordered (x, l), Listed)
    fun sequent (l, p) = Ordered (number proved, Ordered (l, p))
    fun is_theorem p = Ordered (number theorem, p)
    val program = coded DeductionTranslator.translator
  in
    (* for each correct proof in Stage01 the program gives a correct proof in Stage00. For each sequent (l, p) that is proved there is z, which
       is (l => p), and it is proved in Stage00 *)
    val correct = every ["steps", "facts"] (chain [Set s, Set facts, In (Ordered (s, facts), CorrectSteps stage01_rules)]
      (Exists ("s1", Exists ("y1", conj [Set s1, Set y1, In (Ordered (s1, y1), CorrectSteps stage00_rules), In (Triple (program, s, s1), Results),
        every ["l", "p"] (chain [Set l, Set p, occ (sequent (l, p), facts)] (Exists ("z", conj [Set z, In (Triple (l, p, z), Chains), occ (is_theorem z, y1)])))]))))
    (* if p is proved from no assumptions, then the checker for the rules of Stage00 accepts the translation, and p is in its result *)
    val accepted = every ["steps", "facts", "p"] (chain [Set s, Set facts, Set p, In (Ordered (s, facts), CorrectSteps stage01_rules), occ (sequent (Nil, p), facts)]
      (Exists ("s1", Exists ("y1", conj [Set s1, Set y1, In (Triple (program, s, s1), Results), In (Triple (coded (checker stage00_rules), s1, y1), Results), occ (is_theorem p, y1)]))))
  end
end;
structure DC = DeductionCorrect (structure Before = Stage03 structure S = Stage04 val definitions = []);
structure DA = CompleteChecker (structure Before = Stage03 structure S = Stage04 val definitions = []);
val _ =
  let
    open Stage04
    (* the proof has other names for the bound variables *)
    fun test name th p = check ("deduction: " ^ name) (List.null (assumptions th) andalso statement (DC.is p th) = p)
  in
    test "for each correct proof in Stage01 it gives a correct proof in Stage00: each sequent becomes a chain of implications" DC.translator_correct DeductionStatements.correct;
    test "the checker for Stage00 accepts the translation, and it proves the same theorems" (DC.theorems_kept (DA.accepted_law Stage00Rules.stage00_rules)) DeductionStatements.accepted;
    finish ()
  end;
