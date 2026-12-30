(* theory_chain/SetTheory/translation_tests.ML: what the tests of the translation programs share: programs and lists of steps are run in
   ML, without proofs, and the statements that must be proved about a program. Load after stage_checkers.ML, correct_proofs.ML and
   translator.ML. *)
structure RunInML =
struct
  local open Terms Names CodeNames ProgramNames CheckerNames StageRules
  in
    exception No_result
    val constants = (Nil, nil_tree) :: (No_parts, Nothing) :: List.tabulate (13, fn n => (number n, Number n)) @
      List.tabulate (12, fn n => (value (C (n, K No_parts)), Pair_tree (Number n, Nothing))) @
      List.tabulate (List.length stage03_rules, fn k => (Translator.digits_term k, digits_tree (digits Translator.width k)))
    (* programs: with their codes, or other constants with their values. What was found before is kept, because the programs are large terms *)
    fun runner programs =
      let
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
      in run end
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
  end
end;

(* what must be proved about a program that translates correct steps for the rules source into correct steps for the rules target. The facts
   with the number dropped are not in the translation *)
structure TranslationStatements =
struct
  local
    open Terms Names CodeNames QuantifierNames ProgramNames ProofNames CheckerNames CorrectNames StageRules
    fun every xs p = List.foldr Forall p xs fun chain ps q = List.foldr Implies q ps
    fun conj ps = case List.rev ps of last :: rest => List.foldl And last rest | [] => Not False
    val [s, l, x, s1, y1, t, d] = List.map Variable ["tr.steps", "tr.facts", "tr.x", "tr.s1", "tr.y1", "tr.t", "tr.d"]
    fun occ (x, l) = In (Ordered (x, l), Listed)
    val fact = Ordered (number 8, x)
  in
    fun correct (source, target, translator, dropped) =
      every ["tr.steps", "tr.facts"] (chain [Set s, Set l, In (Ordered (s, l), CorrectSteps source)]
        (Exists ("tr.s1", Exists ("tr.y1", conj [Set s1, Set y1, In (Ordered (s1, y1), CorrectSteps target), In (Triple (coded translator, s, s1), Results),
          Forall ("tr.t", Implies (Set t, Implies (occ (t, l), Or (occ (t, y1), Exists ("tr.d", And (Set d, Equal (t, Ordered (number dropped, d))))))))]))))
    fun accepted (source, target, translator) =
      every ["tr.steps", "tr.facts", "tr.x"] (chain [Set s, Set l, Set x, In (Ordered (s, l), CorrectSteps source), occ (fact, l)]
        (Exists ("tr.s1", Exists ("tr.y1", conj [Set s1, Set y1, In (Triple (coded translator, s, s1), Results),
          In (Triple (coded (checker target), s1, y1), Results), occ (fact, y1)]))))
  end
end;
