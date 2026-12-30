(* theory_chain/SetTheory/exchange_correct.ML: the result of the program in exchange_translator.ML is always correct, proved in Stage04.
   Load after step_translation.ML and exchange_translator.ML. Untrusted: each step is made by S. *)
functor ExchangeCorrect (structure Before : STAGE03 structure S : STAGE04 where type stage03 = Before.theorem
                         val definitions : Kernel.theorem list) =
struct
  structure E = ExchangeTranslator
  structure Common = StepTranslation (structure Before = Before structure S = S val definitions = definitions
    val source_rules = StageRules.stage03_rules val target_rules = StageRules.stage02_rules
    val dropped = StageRules.exchanged val main_rule = E.leibniz_rule
    val program_names = List.filter (fn x => not (List.exists (fn (y, _) => x = y) Translator.names)) (List.map #1 E.names)
    val step_named = E.step_program Translator.digits_term (CheckerNames.Any (Terms.Variable (#name E.leibniz)))
    val translator = E.translator)
  open Terms S Common.W.K_.P.M.H.Tools.Rules Common.W.K_.P.M Names Common.W.K_.P.M.H CodeNames QuantifierNames ProgramNames ProofNames CheckerNames CorrectNames Common.W.K_.P Common.W.K_ Common.W Common

  (* ---- the parts without recursion, that need that some variables are different ---- *)
  fun turned_differ (a, b) = let val e = Equal (v b, v a) in discharge e (by [assume (differ (a, b)), turn (assume e)] False) end
  fun spec_of f (p, pairs, more) = part_law_spec f (p, fn _ => List.map differ pairs @ more)
  fun law_of laws (part as (p : part, pairs, _)) =
    law_of_commands (names, laws, List.concat (List.map (fn ab => [assume (differ ab), turned_differ ab]) pairs), same_facts) (#commands p) (spec_of (coded_part p) part)
  fun assumed_for (part as (p : part, _, _)) = assumed_law (spec_of (v (#name p)) part)
  val k_differs = [("k", "i"), ("k", "j")]
  val none = [] : formula list
  val first_parts = [(E.first, [], none), (E.second, [], none), (E.join, [], none), (E.right, k_differs, none), (E.turned, k_differs, none)]
  val (a_differs, b_differs, d_differs) = ([("a", "b"), ("a", "d"), ("a", "k")], [("b", "d"), ("b", "k"), ("b", "i")], [("d", "i"), ("d", "j")])
  val equal_parts = [(E.equal_1, a_differs @ List.take (b_differs, 2), none),
    (E.equal_2, ("k", "i") :: ("d", "i") :: a_differs @ b_differs, none), (E.equal_3, k_differs @ d_differs @ b_differs, none), (E.equal_4, d_differs, none)]
  val equal_part = (E.equal, k_differs @ d_differs @ a_differs @ b_differs, none)
  val left_part = (E.left_spec, k_differs, none)
  val all_assumed = List.map assumed_for (first_parts @ equal_parts @ [left_part]) @ basic_assumed
  val simple_parts = first_parts @ equal_parts @ [equal_part]
  val simple_laws = List.map (law_of all_assumed) simple_parts

  (* ---- the programs for new variables. The result of the program with the number n for i, j, k is none of them, and it is (n, m) for some
     set m ---- *)
  val (new_name, m_name) = ("tr.new", "tr.m")
  fun pair_with n d = Exists (m_name, And (Set (v m_name), Equal (d, Ordered (number n, v m_name))))
  fun new_parts (f, n) (i, j, k) d = [Set d, gives (f, Ordered (i, Ordered (j, k)), d)] @ List.map (fn x => Not (Equal (d, x))) [i, j, k] @ [pair_with n d]
  fun new_exists fn_ ijk = Exists (new_name, conj (new_parts fn_ ijk (v new_name)))
  val (vi, vj, vk) = (v "i", v "j", v "k")
  fun new_formula fn_ = every ["i", "j", "k"] (chain [Set vi, Set vj, Set vk] (new_exists fn_ (vi, vj, vk)))
  fun candidate_set n m = by [pair_set (number n, number m), number_set n, number_set m] (Set (E.candidate n m))
  datatype known_value = Is of int | None_of of int list  (* a variable is this candidate, or none of these *)
  fun new_law n =
    let
      val candidate = E.candidate n
      val sets = List.map (assume o Set) [vi, vj, vk]
      val candidate_sets = List.tabulate (4, candidate_set n)
      fun apart (m, m') = is (Not (Equal (candidate m, candidate m'))) (
        let val e = Equal (candidate m, candidate m')
            val both = by (pair_parts (number n, number m) (number n, number m') :: number_set n :: number_set m :: number_set m' :: [assume e]) (Equal (number m, number m'))
        in discharge e (if m < m' then by [less (m, m'), both] False else by [less (m', m), turn both] False) end)
      val all_apart = List.concat (List.tabulate (4, fn m => List.mapPartial (fn m' => if m = m' then NONE else SOME (apart (m, m'))) [0, 1, 2, 3]))
      fun equation (x, m) = Equal (v x, candidate m)
      fun other (x, m) = let val e = Equal (candidate m, v x) in discharge e (by [assume (Not (equation (x, m))), turn (assume e)] False) end
      val goal = new_exists (coded (E.fresh_program n), n) (vi, vj, vk)
      (* the values of i, j, k are known well enough to run the program. Its result is the candidate now *)
      fun leaf now values =
        let
          val terms = List.map (fn (_, Is m) => candidate m | (x, _) => v x) values
          val (i, j, k) = case terms of [i, j, k] => (i, j, k) | _ => raise Fail "new_law"
          val others = List.concat (List.map (fn (x, None_of ms) => List.map (fn m => other (x, m)) ms | _ => []) values)
          val equal = List.mapPartial (fn (x, Is m) => SOME (turn (assume (equation (x, m)))) | _ => NONE) values
          val known = sets @ candidate_sets @ all_apart @ others
          val input = Pair_tree (Set_tree i, Pair_tree (Set_tree j, Set_tree k))
          val (_, run) = run_program {known = known, unfold = no_unfold} [] (E.fresh_program n) input
          val d = candidate now
          val shape = witness (number now, m_name, And (Set (v m_name), Equal (d, Ordered (number n, v m_name)))) (by [number_set now, Q.reflexive d] (And (Set (number now), Equal (d, d))))
          val parts = new_parts (coded (E.fresh_program n), n) (i, j, k) d
          val ths = List.nth (candidate_sets, now) :: run :: List.map (fn x => by known (Not (Equal (d, x)))) [i, j, k] @ [shape]
          val th = join (ListPair.mapEq (fn (p, th) => is p th) (parts, ths))
          val th = witness (d, new_name, conj (new_parts (coded (E.fresh_program n), n) (i, j, k) (v new_name))) th
        in Q.replace equal th goal end
      fun set x value = List.map (fn (y, old) => (y, if x = y then value else old))
      (* the tests of the program one after the other *)
      fun step s now values = if s > 3 then leaf now values else test s now ["i", "j", "k"] values
      and test s now [] values = step (s + 1) now values
        | test s now (x :: xs) values =
            case #2 (valOf (List.find (fn (y, _) => x = y) values)) of
              Is m => if m = now then step (s + 1) s values else test s now xs values
            | None_of ms => if List.exists (fn m => m = now) ms then test s now xs values else
                let val e = equation (x, now)
                    val yes = discharge e (step (s + 1) s (set x (Is now) values))
                    val no = discharge (Not e) (test s now xs (set x (None_of (now :: ms)) values))
                in by [yes, no] goal end
    in is (new_formula (coded (E.fresh_program n), n)) (close ["i", "j", "k"] (given [Set vi, Set vj, Set vk] (step 1 0 [("i", None_of []), ("j", None_of []), ("k", None_of [])]))) end
  val new_programs = ListPair.zip (E.fresh_names, [0, 1, 2])
  val new_laws = List.map (fn (_, n) => new_law n) new_programs

  (* ---- ((i in c) -> (j in c)): the program that first finds a, b, d ---- *)
  val equal_name = #name E.equal
  val left_named = E.left_program (List.map (Any o v) E.fresh_names) (Any (v equal_name))
  val left_law =
    let
      val spec as {vars, env, makes, ...} = spec_of (coded left_named) left_part
      val hyps = law_hyps spec (sv, yv)
      val known = List.map assume hyps
      val sets = List.take (known, List.length vars + 2)
      val ijk = (vi, vj, vk)
      fun found n = v ("tr.n" ^ Int.toString n)
      (* the three new variables, one after the other. facts: the parts of new_parts for each *)
      fun open_all [] facts = body (List.rev facts)
        | open_all ((f, n) :: rest) facts =
            let val th = cut (List.map (fn t => by sets (Set t)) [vi, vj, vk]) (values (assume (new_formula (v f, n))) [vi, vj, vk])
            in take ("tr.n" ^ Int.toString n) (is (new_exists (v f, n) ijk) th) (fn h => open_all rest (split h 6 :: facts)) end
      and body facts =
        let
          fun shape n = List.nth (List.nth (facts, n), 5)
          fun apart (n, n') =
            let val e = Equal (found n, found n')
            in discharge e (take "tr.m1" (shape n) (fn h => take "tr.m2" (shape n') (fn h' =>
                 use (Q.transitive (turn (and_right h)) (Q.transitive (assume e) (and_right h'))) (not_equal (n, v "tr.m1") (n', v "tr.m2") [and_left h, and_left h'])))) end
          val new_sets = List.map hd facts
          val facts_here = known @ new_sets @ List.concat (List.map (fn ths => List.take (List.drop (ths, 2), 3)) facts) @ List.map apart [(0, 1), (0, 2), (1, 2)]
          val new_env = List.map v vars @ [found 0, found 1, found 2]
          val th = values (assume (law_formula (spec_of (v equal_name) equal_part))) (new_env @ [sv, yv])
          val premises = List.length (law_hyps (spec_of (v equal_name) equal_part) (sv, yv))
          fun all_cut 0 th = th
            | all_cut n th = (case statement th of
                Implies (p, _) => all_cut (n - 1) (cut [case List.find (fn h => statement h = p) facts_here of SOME h => h | NONE => by facts_here p] th)
              | _ => raise Fail "left_law")
          val makes = List.map value makes
          val all = (v equal_name, tuple new_env, sv, yv, makes)
        in open_result all (is (result_formula all) (all_cut premises th)) (fn (s1, y1) => fn a :: b :: c :: run :: rest =>
             let
               fun unfold _ t _ =
                 case List.find (fn (f, _) => t = v f) new_programs of
                   SOME (_, n) => (Set_tree (found n), List.nth (List.nth (facts, n), 1)) | NONE => (Set_tree s1, run)
               val (_, run) = run_program {known = a :: sets @ new_sets @ List.map (assume o Set o v) (equal_name :: E.fresh_names), unfold = unfold}
                 (List.map (Any o v) (equal_name :: E.fresh_names)) left_named (Pair_tree (env_tree env, Set_tree sv))
               val all = (coded left_named, value env, sv, yv, makes)
             in has_result all (s1, y1) (a :: b :: c :: is (gives (coded left_named, Ordered (value env, sv), s1)) run :: rest) end
           | _ => raise Fail "left_law") end
    in with_law spec (is (law_formula spec) (close (vars @ ["tr.s", "tr.y"]) (given hyps (open_all new_programs [])))) end

  (* ---- the recursion: input ((i, (j, k)), (x, y)). The program works for i, j, x and y, for each k that is not i or j ---- *)
  val exchange_name = E.exchange_name
  val xr = v exchange_name
  fun exchanges_spec self (x, y) = {vars = ["k"], f = xr, env = E.exchange_env self (x, y), needs = E.exchange_needs,
    extra = fn (_ : term) => List.map differ k_differs, makes = E.exchange_makes (x, y)}
  fun exchanges xy = law_formula (exchanges_spec (X exchange_name) xy)
  val [xp, xq, xp', xq', xi, xj, xk, xc] = List.map X ["p", "q", "p'", "q'", "i", "j", "k", "c"]
  val (with_p, with_q) = (exchanges (xp, xp'), exchanges (xq, xq'))
  val [p_same, p_left, p_right, p_both, p_to, p_all_k, p_all_c] = E.exchange_parts
  val exchange_parts = [(p_same, [], [wp]), (p_left, k_differs, []), (p_right, k_differs, []), (p_both, k_differs, []),
    (p_to, k_differs, [with_p, with_q]), (p_all_k, k_differs, [with_p]), (p_all_c, k_differs @ [("c", "i"), ("c", "j"), ("c", "k")], [with_p])]
  val exchange_laws = List.map (fn part as (p : part, _, _) =>
    let
      (* in the first part p is a formula only because the program for i and p works for it *)
      val {vars, f, env = _, needs, extra, makes} = works_spec xp
      val works_here = assumed_law {vars = vars, f = f, env = D (K self, D (X i0, xp)), needs = needs, extra = extra, makes = makes}
      val laws = if #name p = #name p_same then works_here :: basic_assumed else List.map (assumed_law o exchanges_spec (X exchange_name)) [(xp, xp'), (xq, xq')] @ all_assumed
    in law_of laws part end) exchange_parts
  val exchange_branches = List.map (fn (p, pairs, more) => (p, fn (_ : term) => List.map differ pairs @ more)) exchange_parts
  val whole : whole = {name = exchange_name, named = E.exchange_program (fn p : part => Any (v (#name p))), parts = ListPair.zipEq (exchange_branches, exchange_laws)}
  val (left_x, left_y) = (member xi xc, member xj xc)
  val (right_x, right_y) = (member xc xi, member xc xj)
  val (both_x, both_y) = (member xi xi, member xj xj)
  val (to_x, to_y) = (Tr.to (xp, xq), Tr.to (xp', xq'))
  val (k_x, k_y) = (Tr.all (xk, xp), Tr.all (xk, xp'))
  val (c_x, c_y) = (Tr.all (xc, xp), Tr.all (xc, xp'))
  val i_not_j = differ ("i", "j")
  val [law_same, law_left, law_right, law_both, law_to, law_all_k, law_all_c] = ListPair.mapEq (fn (branch, conditions) => case_law whole [] branch conditions)
    (exchange_branches, [[], [differ_patterns (left_x, left_y)], [differ_patterns (right_x, right_y), i_not_j], [differ_patterns (both_x, both_y), i_not_j],
      [differ_patterns (to_x, to_y)], [differ_patterns (k_x, k_y)], [differ_patterns (c_x, c_y)]])
  fun exchange_result (x, y) = result_formula (xr, value (E.exchange_env (X exchange_name) (x, y)), sv, yv, List.map value (E.exchange_makes (x, y)))

  (* ---- what is ready for a fact (i, j, x, y): the programs work. This says nothing about the list ---- *)
  val exchanged_vars = ["i", "j", "x", "y"]
  fun ready_parts (x, y) = [works x, works y, exchanges (x, y)]
  fun ready xy = conj (ready_parts xy)
  fun ready_at ts (_ : term) = at_terms exchanged_vars ts (ready (X "x", X "y"))
  (* the rules 50 to 55. sets, premises, earlier, works_for: as in the type ready *)
  fun new_ready k sets premises earlier works_for =
    let
      val hyps = law_hyps (exchanges_spec (X exchange_name) (xp, xp')) (sv, yv)     (* the same for all formulas *)
      val known = List.map assume hyps
      val (k_set, basic, needed, k_differ) = (hd known, List.take (tl known, 3), List.take (List.drop (known, 4), List.length E.exchange_needs),
        List.drop (known, 4 + List.length E.exchange_needs))
      val here = k_set :: sets
      fun set p = set_of_value here p
      fun apply law conditions ps extras =
        let val ps = [xi, xj, xk] @ ps
        in cut (conditions @ List.map set ps @ basic @ needed @ extras) (values law (List.map value ps @ [sv, yv])) end
      fun same_case works_x x = apply law_same [] [x] [works_x]
      fun finish (works_x, works_y) (x, y) th =
        let val program = close ["k", "tr.s", "tr.y"] (given hyps (is (exchange_result (x, y)) th))
        in is (ready (x, y)) (join (ListPair.mapEq (fn (p, th) => is p th) (ready_parts (x, y), [works_x, works_y, program]))) end
      (* x and y are equal, or not *)
      fun cases works_x (x, y) third =
        let
          val goal = exchange_result (x, y)
          val same = Equal (value x, value y)
          val one = discharge same (Q.replace [assume same] (is (exchange_result (x, x)) (same_case works_x x)) goal)
          val two = discharge (Not same) (is goal (third (assume (Not same))))
        in by [one, two] goal end
      (* if x and y are different, then i and j are *)
      fun different (x, y) not_same =
        let val e = Equal (vi, vj)
        in is i_not_j (discharge e (use (Q.replace [assume e] (Q.reflexive (value x)) (Equal (value x, value y))) not_same)) end
      fun works_pair (p, q) = cut [set p, set q] (values works_member [value p, value q])
      fun parts_of (x, y) = case split (is (ready (x, y)) (earlier [xi, xj, x, y])) 3 of [a, b, c] => (a, b, c) | _ => raise Fail "new_ready"
      fun member_case law (x, y) (p, q) (p', q') conditions ps =
        let val works_x = works_pair (p, q)
        in finish (works_x, works_pair (p', q')) (x, y) (cases works_x (x, y) (fn not_same => apply law (conditions not_same) ps k_differ)) end
    in case k - copied of
         0 => let val works_p = works_for xp in finish (works_p, works_p) (xp, xp) (same_case works_p xp) end
       | 1 => member_case law_left (left_x, left_y) (xi, xc) (xj, xc) (fn h => [h]) [xc]
       | 2 => member_case law_right (right_x, right_y) (xc, xi) (xc, xj) (fn h => [h, different (right_x, right_y) h]) [xc]
       | 3 => member_case law_both (both_x, both_y) (xi, xi) (xj, xj) (fn h => [h, different (both_x, both_y) h]) []
       | 4 =>
           let
             val ((w_p, w_p', first), (w_q, w_q', second)) = (parts_of (xp, xp'), parts_of (xq, xq'))
             fun works_both (p, q) ths = cut (List.map set [p, q] @ ths) (values works_to [value p, value q])
             val (works_x, works_y) = (works_both (xp, xq) [w_p, w_q], works_both (xp', xq') [w_p', w_q'])
           in finish (works_x, works_y) (to_x, to_y) (cases works_x (to_x, to_y) (fn not_same =>
                apply law_to [not_same] [xp, xq, xp', xq'] (k_differ @ [first, second]))) end
       | 5 =>
           let
             val (w_p, w_p', first) = parts_of (xp, xp')
             val c_differ = tl premises                    (* c is not i and not j *)
             fun works_one p th = cut [set xc, set p, th] (values works_all [v "c", value p])
             val (works_x, works_y) = (works_one xp w_p, works_one xp' w_p')
             val e = Equal (v "c", vk)
             val goal = exchange_result (c_x, c_y)
             fun third not_same =
               let
                 val not_same_k = Q.replace [assume e] not_same (differ_patterns (k_x, k_y))
                 val one = discharge e (Q.replace [turn (assume e)] (is (exchange_result (k_x, k_y)) (apply law_all_k [not_same_k] [xp, xp'] (k_differ @ [first]))) goal)
                 val two = discharge (Not e) (is goal (apply law_all_c [not_same] [xc, xp, xp'] (k_differ @ c_differ @ [assume (Not e), first])))
               in by [one, two] goal end
           in finish (works_x, works_y) (c_x, c_y) (cases works_x (c_x, c_y) third) end
       | _ => raise Fail "new_ready" end

  (* ---- the law of Leibniz ---- *)
  val leibniz_part = (E.leibniz, k_differs, [with_p])
  val leibniz_name = #name E.leibniz
  val leibniz_law = law_of (assumed_law (exchanges_spec (K xr) (xp, xp')) :: all_assumed) leibniz_part
  fun main ({sets, premises, basic, in_y1, earlier, ...} : main_input) (s1, y1) =
    let
      val {vars, env, needs, makes, ...} = spec_of (v leibniz_name) leibniz_part
      val works_here = List.nth (split (is (ready (xp, xp')) (earlier [xi, xj, xp, xp'])) 3, 2)
      val th = values (assume (law_formula (spec_of (v leibniz_name) leibniz_part))) (List.map v vars @ [s1, y1])
      val th = cut (List.map (fn x => by sets (Set (v x))) vars @ basic @ [in_y1 (hd needs, hd premises)] @ List.drop (premises, 2) @ [works_here]) th
    in ((v leibniz_name, value env, s1, y1, List.map value makes), th) end
  val ready_facts : ready = {names = exchanged_vars, at = ready_at, longer = fn _ => fn _ => fn _ => fn _ => fn th => th, new = new_ready, main = main}

  (* ---- the programs for their names ---- *)
  fun programs_out th =
    let
      val candidates = List.concat (List.map (fn (_, n) => List.tabulate (4, candidate_set n)) new_programs)
      fun part_out ((part as (p : part, _, _), {law, ...} : law), th) =
        put_program (#name p, coded_part p) [set_proof (#name p, part_program p), (law_formula (spec_of (v (#name p)) part), law)] th
      val th = part_out ((leibniz_part, leibniz_law), th)
      val th = put_does (exchange_name, E.exchange_program part_program) th
      val th = put_program (#name E.left_spec, coded left_named) [set_proof (#name E.left_spec, left_named), (law_formula (spec_of (v (#name E.left_spec)) left_part), #law left_law)] th
      val th = List.foldl (fn (((f, n), law), th) =>
          put_program (f, coded (E.fresh_program n)) [(Set (v f), prog_set (candidates @ numbers) (E.fresh_program n)), (new_formula (v f, n), law)] th)
        th (ListPair.zipEq (new_programs, new_laws))
    in List.foldl part_out th (List.rev (ListPair.zipEq (simple_parts, simple_laws))) end

  (* s, l: for a correct proof s of what is in l, by the rules of Stage03, the program gives a correct proof by the rules of Stage02 of all
     that is in l but the facts "y is x with some i replaced by j" *)
  val translator_correct = Common.translator_correct (ready_facts, programs_out)
  (* and the checker for Stage02 accepts it, with the same theorems *)
  val theorems_kept = Common.theorems_kept translator_correct
end;
