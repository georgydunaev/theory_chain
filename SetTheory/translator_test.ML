(* theory_chain/SetTheory/translator_test.ML: the program of translator.ML on a small proof, run directly in ML, and the statements
   of translator_correct.ML. Load after translator_correct.ML, complete.ML and ../Stage01/kernel_test.ML (check, finish). *)
structure Example =
struct
  open Terms Names CodeNames ProgramNames CheckerNames StageRules
  (* ---- to run programs and the checker in ML, without proofs ---- *)
  exception No_result
  val loop = Translator.translate_loop Translator.translate_step
  val programs = List.map (fn p => (coded p, Program p)) (loop :: List.map #2 Translator.names)
  val constants = (Nil, nil_tree) :: (No_parts, Nothing) :: List.tabulate (13, fn n => (number n, Number n)) @
    List.tabulate (List.length stage02_rules, fn k => (Translator.digits_term k, digits_tree (digits Translator.width k)))
  (* what was found before is kept, because the programs are large terms *)
  val found = ref ([] : (term * tree) list)
  fun look c ps = Option.map #2 (List.find (fn (t, _) => t = c) ps)
  fun constant c =
    case look c (!found) of
      SOME t => t
    | NONE => (case look c (constants @ programs) of SOME t => (found := (c, t) :: !found; t) | NONE => raise No_result)
  fun run prog x =
    case (prog, x) of
      (Input, _) => x | (Const c, _) => constant c | (Both (a, b), _) => Pair_tree (run a x, run b x)
    | (Fst, Pair_tree (a, _)) => a | (Snd, Pair_tree (_, b)) => b | (Seq (a, b), _) => run b (run a x)
    | (If (a, b, c, d), _) => if run a x = run b x then run c x else run d x
    | (Go, Pair_tree (Program p, a)) => run p a | (Named p, _) => run p x | _ => raise No_result
  fun list_of (Pair_tree (Number 6, Pair_tree (a, l))) = a :: list_of l | list_of _ = []
  fun number_of ds = let fun all n (Pair_tree (Number d, ds)) = all (2 * n + d) ds | all n _ = n in all 0 ds end
  fun value_tree values a =
    case a of X x => #2 (valOf (List.find (fn (y, _) => x = y) values)) | K _ => Nothing
            | D (a, b) => Pair_tree (value_tree values a, value_tree values b) | C (n, a) => Pair_tree (Number n, value_tree values a)
  (* the facts that correct steps prove. No result, if a step is wrong *)
  fun proves (rules : rule list) steps =
    let
      fun one (Pair_tree (ds, ts), facts) =
            let
              val {variables, different, premises, result} = List.nth (rules, number_of ds) handle Subscript => raise No_result
              fun parts [] _ = [] | parts [x] t = [(x, t)] | parts (x :: xs) (Pair_tree (a, b)) = (x, a) :: parts xs b | parts _ _ = raise No_result
              val here = value_tree (parts variables ts)
            in if List.all (fn (a, b) => here a <> here b) different andalso List.all (fn p => List.exists (fn q => q = here p) facts) premises
               then here result :: facts else raise No_result end
        | one _ = raise No_result
    in List.foldr one [] (list_of steps) end

  (* ---- the proof: from (a -> b) and (b -> a), where b is (not (not a)): (x -> y), where x is (all k (a -> c)) and y is
     (all k (b -> c)), and c is (all i (k in i)) ---- *)
  fun to (p, q) = with_number (2, [p, q]) fun all (i, p) = with_number (4, [i, p]) fun cons (p, l) = cons_tree (p, l)
  val (i, j, k) = (Number 0, Number 1, Number 2)
  val bottom = Pair_tree (Number 0, Nothing)
  val (a, inner) = (with_number (3, [i, j]), with_number (3, [k, i]))
  val not_a = to (a, bottom)
  val (b, c) = (to (not_a, bottom), all (i, inner))
  val (ab, ba) = (to (a, b), to (b, a))
  val one = cons (ba, nil_tree)
  val l = cons (ab, one)
  val (x, y) = (all (k, to (a, c)), all (k, to (b, c)))
  fun step (n, values) = let val {variables, ...} : rule = List.nth (stage02_rules, n)
                         in (n, List.map (fn x => #2 (valOf (List.find (fn (y, _) => x = y) values))) variables) end
  val to_parts = [(a, bottom), (not_a, bottom), (a, b), (b, a)]
  fun replace n values = (n, [("l", l), ("a", a), ("b", b)] @ values)
  val steps =
    [(0, []), (1, [("i", i), ("j", j)])] @ List.map (fn (p, q) => (2, [("p", p), ("q", q)])) to_parts @
    [(22, []), (23, [("p", ba), ("l", nil_tree)]), (23, [("p", ab), ("l", one)]), (24, [("p", ab), ("l", one)]), (24, [("p", ba), ("l", nil_tree)]),
     (25, [("p", ba), ("q", ab), ("l", one)]), (35, [("l", l), ("p", ab)]), (35, [("l", l), ("p", ba)]),
     (4, [("i", k)]), (5, [("i", k), ("j", i), ("k", j)])] @ List.map (fn (p, q) => (6, [("i", k), ("p", p), ("q", q)])) to_parts @
    [(26, [("i", k)]), (27, [("i", k), ("p", ba), ("l", nil_tree)]), (27, [("i", k), ("p", ab), ("l", one)]),
     (1, [("i", k), ("j", i)]), (3, [("i", i), ("p", inner)]), replace 46 [], replace 45 [("p", c)],
     replace 47 [("p", a), ("p'", b), ("q", c), ("q'", c)], replace 48 [("i", k), ("p", to (a, c)), ("p'", to (b, c))], replace 49 [("p", x), ("p'", y)]]
  val old = steps_tree stage02_rules (List.rev (List.map step steps))
  val fact = with_number (proved, [l, to (x, y)])
  val new = run Translator.translator old
  fun is_in t ts = List.exists (fn u => t = u) ts
end;
val _ =
  let
    open Example
    fun accepted rules steps = is_in fact (proves rules steps) handle No_result => false
  in
    check "translator: a proof with the rule of replacement is correct in Stage02" (accepted stage02_rules old);
    check "translator: it is not a proof in Stage01" (not (accepted stage01_rules old));
    check "translator: its translation is a correct proof of the same in Stage01" (accepted stage01_rules new);
    check "translator: all facts but those about replaced formulas are in the translation"
      (List.all (fn t => (case t of Pair_tree (Number 10, _) => true | _ => is_in t (proves stage01_rules new))) (proves stage02_rules old))
  end;
structure TT = TranslatorCorrect (structure Before = Stage03 structure S = Stage04 val definitions = []);
structure TA = CompleteChecker (structure Before = Stage03 structure S = Stage04 val definitions = []);
val _ =
  let
    open Terms Stage04 Names CodeNames QuantifierNames ProgramNames ProofNames CheckerNames CorrectNames StageRules
    fun every xs p = List.foldr Forall p xs fun chain ps q = List.foldr Implies q ps
    fun conj ps = case List.rev ps of last :: rest => List.foldl And last rest | [] => Not False
    val [s, l, x, s1, y1, t, d] = List.map Variable ["tr.steps", "tr.facts", "tr.x", "tr.s1", "tr.y1", "tr.t", "tr.d"]
    val translator = coded Translator.translator
    fun occ (x, l) = In (Ordered (x, l), Listed)
    fun test name th p = check ("translator: " ^ name) (List.null (assumptions th) andalso statement th = p)
    val accepted = TA.accepted_law stage01_rules
    val fact = Ordered (number 8, x)
  in
    test "for each correct proof in Stage02 it gives a correct proof in Stage01 of all that is not about replaced formulas" TT.translator_correct
      (every ["tr.steps", "tr.facts"] (chain [Set s, Set l, In (Ordered (s, l), CorrectSteps stage02_rules)]
        (Exists ("tr.s1", Exists ("tr.y1", conj [Set s1, Set y1, In (Ordered (s1, y1), CorrectSteps stage01_rules), In (Triple (translator, s, s1), Results),
          Forall ("tr.t", Implies (Set t, Implies (occ (t, l), Or (occ (t, y1), Exists ("tr.d", And (Set d, Equal (t, Ordered (number 10, d))))))))])))));
    test "the checker for Stage01 accepts the translation, and it proves the same theorems" (TT.theorems_kept accepted)
      (every ["tr.steps", "tr.facts", "tr.x"] (chain [Set s, Set l, Set x, In (Ordered (s, l), CorrectSteps stage02_rules), occ (fact, l)]
        (Exists ("tr.s1", Exists ("tr.y1", conj [Set s1, Set y1, In (Triple (translator, s, s1), Results),
          In (Triple (coded (checker stage01_rules), s1, y1), Results), occ (fact, y1)])))));
    finish ()
  end;
