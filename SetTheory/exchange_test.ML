(* theory_chain/SetTheory/exchange_test.ML: the program of exchange_translator.ML on small proofs, run directly in ML, and the statements of
   exchange_correct.ML. Load after translation_tests.ML, exchange_correct.ML, complete.ML and ../Stage01/kernel_test.ML (check, finish). *)
structure ExchangeExample =
struct
  open Terms Names CodeNames ProgramNames CheckerNames StageRules RunInML
  structure E = ExchangeTranslator
  val loop = Translator.translate_loop E.translate_step
  val pairs = List.concat (List.tabulate (3, fn n => List.tabulate (4, fn m => (n, m))))
  val run = runner (List.map (fn p => (coded p, Program p)) (loop :: List.map #2 E.names) @
    List.map (fn (n, m) => (E.candidate n m, Pair_tree (Number n, Number m))) pairs)
  fun to (p, q) = with_number (2, [p, q]) fun all (i, p) = with_number (4, [i, p]) fun member (a, b) = with_number (3, [a, b])
  val bottom = Pair_tree (Number 0, Nothing)
  fun no p = to (p, bottom) fun both (p, q) = no (to (to (p, q), no (to (q, p))))
  fun same k (i, j) = all (k, both (member (k, i), member (k, j)))
  fun steps_of steps = steps_tree stage03_rules (List.rev (List.map (fn (n, values) =>
    let val {variables, ...} : rule = List.nth (stage03_rules, n)
    in (n, List.map (fn x => #2 (valOf (List.find (fn (y, _) => x = y) values))) variables) end) steps))
  (* the law of Leibniz for the list with (i in j), and for a formula with all cases: the steps, and what they prove *)
  fun example (i, j, k, c) =
    let
      val e = member (i, j)
      val l = cons_tree (e, nil_tree)
      fun rule n values = (n, [("i", i), ("j", j), ("k", k), ("c", c), ("l", l)] @ values)
      fun join (p, p') (q, q') = rule 54 [("p", p), ("p'", p'), ("q", q), ("q'", q')]
      val same_one = (all (i, bottom), all (i, bottom))
      val (one, two, three) = ((member (i, c), member (j, c)), (member (c, i), member (c, j)), (member (i, i), member (j, j)))
      fun arrow (p, p') (q, q') = (to (p, q), to (p', q'))
      val first = arrow one two
      val second = arrow three same_one
      val third = arrow first second
      fun for_all k (p, p') = (all (k, p), all (k, p'))
      fun step_all k (p, p') = (55, [("i", i), ("j", j), ("c", k), ("p", p), ("p'", p')])
      val fourth = for_all k third
      val last as (x, y) = for_all c fourth
    in (steps_of [(0, []), (3, [("i", i), ("p", bottom)]), (1, [("i", i), ("j", j)]), (22, []), (23, [("p", e), ("l", nil_tree)]),
         rule 50 [("p", #1 same_one)], rule 51 [], rule 52 [], rule 53 [], join one two, join three same_one, join first second,
         step_all k third, step_all c fourth, rule 56 [("p", x), ("p'", y)]],
        with_number (proved, [l, to (same k (i, j), to (x, y))])) end
  fun accepted rules fact steps = List.exists (fn q => q = fact) (proves rules steps) handle No_result => false
  fun test name variables =
    let val (old, fact) = example variables
        val new = run E.translator old
    in check ("exchange: " ^ name ^ ": correct in Stage03, but not in Stage02") (accepted stage03_rules fact old andalso not (accepted stage02_rules fact old));
       check ("exchange: " ^ name ^ ": the translation is a correct proof of the same in Stage02") (accepted stage02_rules fact new);
       check ("exchange: " ^ name ^ ": all facts but those about exchanged variables are in the translation")
         (List.all (fn t => (case t of Pair_tree (Number 11, _) => true | _ => List.exists (fn u => t = u) (proves stage02_rules new))) (proves stage03_rules old)) end
end;
val _ =
  let open ExchangeExample
      fun p n m = Pair_tree (Number n, Number m)
      val [a, b, c, d] = List.map Number [0, 1, 2, 3]
  in
    test "four variables" (a, b, c, d);
    (* these are the candidates of the program for a new variable, so it must take others *)
    test "the first new variables are used already" (p 0 0, p 0 1, p 0 2, p 2 0);
    test "two equal variables" (p 1 0, p 1 0, p 1 1, p 1 2);
    test "the bound variable once more" (p 2 1, p 2 0, p 0 0, p 0 0)
  end;
structure EC = ExchangeCorrect (structure Before = Stage03 structure S = Stage04 val definitions = []);
structure EA = CompleteChecker (structure Before = Stage03 structure S = Stage04 val definitions = []);
val _ =
  let
    open Stage04 StageRules
    val translator = ExchangeTranslator.translator
    fun test name th p = check ("exchange: " ^ name) (List.null (assumptions th) andalso statement th = p)
  in
    test "for each correct proof in Stage03 it gives a correct proof in Stage02 of all that is not about exchanged variables" EC.translator_correct
      (TranslationStatements.correct (stage03_rules, stage02_rules, translator, 11));
    test "the checker for Stage02 accepts the translation, and it proves the same theorems" (EC.theorems_kept (EA.accepted_law stage02_rules))
      (TranslationStatements.accepted (stage03_rules, stage02_rules, translator));
    finish ()
  end;
