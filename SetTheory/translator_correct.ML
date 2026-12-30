(* theory_chain/SetTheory/translator_correct.ML: the result of the program in translator.ML is always correct, proved in Stage04.
   Load after step_translation.ML. Untrusted: each step is made by S. *)
functor TranslatorCorrect (structure Before : STAGE03 structure S : STAGE04 where type stage03 = Before.theorem
                           val definitions : Kernel.theorem list) =
struct
  structure Common = StepTranslation (structure Before = Before structure S = S val definitions = definitions
    val source_rules = StageRules.stage02_rules val target_rules = StageRules.stage01_rules val dropped = StageRules.replaced val main_rule = 49
    val programs = Translator.names val basic_parts = Translator.basic_parts val step_named = Translator.step_program Translator.digits_term (Terms.Variable Translator.replace_name)
    val translator = Translator.translator)
  open Terms S Common.W.K_.P.M.H.Tools.Rules Common.W.K_.P.M Names Common.W.K_.P.M.H CodeNames QuantifierNames ProgramNames ProofNames CheckerNames CorrectNames Common.W.K_.P Common.W.K_ Common.W Common
  val replace_name = Tr.replace_name

  (* ---- the program for the rule of replacement: input ((l, (a, b)), (x, y)). It works for x and y ---- *)
  val rp = v replace_name
  fun replace_env (x, y) = D (X replace_name, D (D (X "l", D (X "a", X "b")), D (x, y)))
  val replace_premises = [Tr.proves (X "l") (Tr.to (X "a", X "b")), Tr.proves (X "l") (Tr.to (X "b", X "a"))]
  fun replaces_spec (x, y) = {vars = [] : string list, f = rp, env = replace_env (x, y), needs = replace_premises, extra = fn y0 => [inside (L, y0)], makes = Tr.replace_makes (x, y)}
  fun replaces xy = law_formula (replaces_spec xy)
  val [p_same, p_here, p_to, p_all] = Tr.replace_parts
  val [xp, xq, xp', xq'] = List.map X ["p", "q", "p'", "q'"]
  val replace_branches = [(p_same, fn _ => [wp]), (p_here, fn _ => []), (p_to, fn y => [replaces (xp, xp'), replaces (xq, xq'), inside (L, y)]),
    (p_all, fn y => [replaces (xp, xp'), inside (L, y)])]
  val replace_laws = List.map (fn (branch as (p : part, extra)) =>
    let
      (* in the first part p is a formula only because the program works for it *)
      val {vars, f, env = _, needs, extra = e, makes} = works_spec xp
      val works_here = assumed_law {vars = vars, f = f, env = D (K self, D (X i0, xp)), needs = needs, extra = e, makes = makes}
      val laws = if #name p = #name p_same then works_here :: basic_assumed else List.map (assumed_law o replaces_spec) [(xp, xp'), (xq, xq')] @ basic_assumed
    in law_of_commands (names, laws, [], move_inside) (#commands p) (part_law_spec (coded_part p) branch) end) replace_branches

  val whole : whole = {name = replace_name, named = Tr.replace_program (fn p : part => Any (v (#name p))), parts = ListPair.zipEq (replace_branches, replace_laws)}
  val [r_same, r_here, r_to, r_all] = replace_branches
  fun replace_result (x, y) = result_formula (rp, value (replace_env (x, y)), sv, yv, List.map value (Tr.replace_makes (x, y)))
  val ab = D (X "a", X "b")
  fun other_conditions (x, y) = [differ_patterns (x, y), differ_patterns (D (x, y), ab)]
  val (to_x, to_y) = (Tr.to (xp, xq), Tr.to (xp', xq'))
  val (all_x, all_y) = (Tr.all (X "i", xp), Tr.all (X "i", xp'))
  val law_same = case_law whole ["pf.l"] r_same []
  val law_here = case_law whole ["pf.l"] r_here [differ ("a", "b")]
  val law_to = case_law whole ["pf.l"] r_to (other_conditions (to_x, to_y))
  val law_all = case_law whole ["pf.l"] r_all (other_conditions (all_x, all_y))

  (* ---- what replacement gives for a fact (l, a, b, x, y) in l0. All this for the variables l, a, b, x, y; l0 is L ---- *)
  val replaced_vars = ["l", "a", "b", "x", "y"]
  val listed_first = [Tr.fact R.list [X "l"], Tr.is_formula (X "a"), Tr.is_formula (X "b")]
  fun ready_parts l0 (x, y) = List.map (fn p => occ (value p, l0)) listed_first @ [works x, works y, substitute (l0, "pf.l", replaces (x, y))]
  fun ready l0 xy = conj (ready_parts l0 xy)
  val (px, py) = (X "x", X "y")
  (* first the terms, then the list, since the list may have the variables l, a, ... of a rule *)
  fun ready_at ts l0 = substitute (l0, "pf.l", at_terms replaced_vars ts (ready L (px, py)))
  (* l, a, b, x, y, r, pf.l: what is ready for a list is ready for a longer one *)
  val ready_longer =
    let
      val longer = Cons (r0, L)
      val hyps = List.map (Set o v) replaced_vars @ [Set r0, Set L, ready L (px, py)]
      val known = List.map assume hyps
      val parts = split (List.last known) 6
      val sets = List.take (known, 5)
      val ext = cut [assume (Set r0), assume (Set L)] (values extends_cons [r0, L])
      val moved_facts = ListPair.map (fn (p, th) => moved ext (value p) (set_of_value sets p) th) (listed_first, parts)
      val program =
        let
          val here = [Set sv, Set yv, correct (sv, yv)] @ List.map (fn p => occ (value p, yv)) replace_premises @ [inside (longer, yv)]
          val known = List.map assume here
          val shorter = cut [assume (Set r0), assume (Set L), List.last known] (values inside_shorter [r0, L, yv])
        in close ["tr.s", "tr.y"] (given here (cut (List.take (known, 5) @ [shorter]) (values (List.nth (parts, 5)) [sv, yv]))) end
      val all = moved_facts @ [List.nth (parts, 3), List.nth (parts, 4), program]
    in close (replaced_vars @ ["tr.r", "pf.l"]) (given hyps (is (ready longer (px, py)) (join (ListPair.mapEq (fn (p, th) => is p th) (ready_parts longer (px, py), all))))) end
  fun for_longer ts sets (r, r_set) (l0, l_set) th = cut (sets @ [r_set, l_set, th]) (values ready_longer (ts @ [r, l0]))
  (* ---- the rules 45 to 48: what is ready for x and y. sets, premises: about the variables of the rule and the list L. earlier, works_for:
     as in the type ready ---- *)
  fun new_ready k sets premises earlier works_for =
    let
      val inside_y = inside (L, yv)
      val hyps = basic_hyps @ List.map (fn p => occ (value p, yv)) replace_premises @ [inside_y]
      val known = List.map assume hyps
      val (basic, needed, all) = (List.take (known, 3), [List.nth (known, 3), List.nth (known, 4)], List.last known)
      fun in_y p in_l = kept_fact sets (L, yv) p in_l all
      fun set p = set_of_value sets p
      val l_a_b = [X "l", X "a", X "b"]
      fun apply law conditions ps needs extras =
        cut (conditions @ List.map set (l_a_b @ ps) @ basic @ needs @ extras) (values law (L :: List.map value (l_a_b @ ps) @ [sv, yv]))
      (* facts: that l is a list, and that a and b are formulas *)
      fun same_case facts works_x x = apply law_same [] [x] [in_y (hd listed_first) (hd facts)] [works_x]
      fun here_case facts different = apply law_here [different] [] (ListPair.mapEq (fn (p, th) => in_y p th) (listed_first, facts) @ needed) []
      fun finish facts (works_x, works_y) (x, y) th =
        let val program = close ["tr.s", "tr.y"] (given hyps (is (replace_result (x, y)) th))
        in is (ready L (x, y)) (join (ListPair.mapEq (fn (p, th) => is p th) (ready_parts L (x, y), facts @ [works_x, works_y, program]))) end
      (* x and y are equal, or they are a and b, or neither *)
      fun cases facts works_x (x, y) third =
        let
          val goal = replace_result (x, y)
          val same = Equal (value x, value y)
          val one = discharge same (Q.replace [assume same] (is (replace_result (x, x)) (same_case facts works_x x)) goal)
          val pairs = Equal (value (D (x, y)), value ab)
          val parts = by (pair_parts (value x, value y) (v "a", v "b") :: assume pairs :: List.map set [x, y, X "a", X "b"]) (And (Equal (value x, v "a"), Equal (value y, v "b")))
          val (x_is, y_is) = (and_left parts, and_right parts)
          val e = Equal (v "a", v "b")
          val different = discharge e (use (Q.transitive x_is (Q.transitive (assume e) (turn y_is))) (assume (Not same)))
          val two = discharge (Not same) (discharge pairs (Q.replace [turn x_is, turn y_is] (is (replace_result (X "a", X "b")) (here_case facts different)) goal))
          val others = [Not same, Not pairs]
          val three = given others (is goal (third (List.map assume others)))
        in by [one, two, three] goal end
      fun parts_of xy = let val ths = split (is (ready L xy) (earlier (List.map X ["l", "a", "b"] @ [#1 xy, #2 xy]))) 6 in (List.take (ths, 3), List.nth (ths, 3), List.nth (ths, 4), List.nth (ths, 5)) end
    in case k - copied of
         0 =>
           let val works_p = works_for xp
               val facts = List.take (premises, 3)
           in finish facts (works_p, works_p) (xp, xp) (same_case facts works_p xp) end
       | 1 =>
           let
             val (xa, xb) = (X "a", X "b")
             val (works_a, works_b) = (works_for xa, works_for xb)
             val same = Equal (v "a", v "b")
             val goal = replace_result (xa, xb)
             val one = discharge same (Q.replace [assume same] (is (replace_result (xa, xa)) (same_case premises works_a xa)) goal)
             val two = discharge (Not same) (is goal (here_case premises (assume (Not same))))
           in finish premises (works_a, works_b) (xa, xb) (by [one, two] goal) end
       | 2 =>
           let
             val (facts, w_p, w_p', first) = parts_of (xp, xp')
             val (_, w_q, w_q', second) = parts_of (xq, xq')
             fun works_both (p, q) ths = cut (List.map set [p, q] @ ths) (values works_to [value p, value q])
             val (works_x, works_y) = (works_both (xp, xq) [w_p, w_q], works_both (xp', xq') [w_p', w_q'])
           in finish facts (works_x, works_y) (to_x, to_y) (cases facts works_x (to_x, to_y) (fn others =>
                apply law_to others [xp, xq, xp', xq'] needed [first, second, all])) end
       | 3 =>
           let
             val (facts, w_p, w_p', first) = parts_of (xp, xp')
             fun works_one p th = cut [set (X "i"), set p, th] (values works_all [v "i", value p])
             val (works_x, works_y) = (works_one xp w_p, works_one xp' w_p')
             val free = Tr.fact R.free_in_none [X "i", X "l"]
           in finish facts (works_x, works_y) (all_x, all_y) (cases facts works_x (all_x, all_y) (fn others =>
                apply law_all others [X "i", xp, xp'] (in_y free (List.nth (premises, 1)) :: needed) [first, all])) end
       | _ => raise Fail "new_ready" end
  (* the rule of replacement itself *)
  fun main ({sets, premises, basic, all_inside, in_y1, earlier} : main_input) (s1, y1) =
    let
      val program = List.last (split (is (ready L (xp, xp')) (earlier (List.map X ["l", "a", "b"] @ [xp, xp']))) 6)
      val th = cut (basic @ ListPair.map in_y1 (replace_premises, tl premises) @ [all_inside]) (values program [s1, y1])
    in ((rp, value (replace_env (xp, xp')), s1, y1, List.map value (Tr.replace_makes (xp, xp'))), th) end
  val ready_facts : ready = {names = replaced_vars, at = ready_at, longer = for_longer, new = new_ready, main = main}

  (* s, l: for a correct proof s of what is in l, by the rules of Stage02, the program gives a correct proof by the rules of Stage01 of all
     that is in l but the facts "y is x with some a replaced by b" *)
  val translator_correct = Common.translator_correct (ready_facts, add_does (replace_name, Tr.replace_program part_program))
  (* and the checker for Stage01 accepts it, with the same theorems *)
  val theorems_kept = Common.theorems_kept translator_correct
end;
