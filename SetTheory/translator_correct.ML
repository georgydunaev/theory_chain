(* theory_chain/SetTheory/translator_correct.ML: the result of the program in translator.ML is always correct, proved in Stage04.
   Load after writers.ML. Untrusted: each step is made by S. *)
functor TranslatorCorrect (structure Before : STAGE03 structure S : STAGE04 where type stage03 = Before.theorem
                           val definitions : Kernel.theorem list) =
struct
  structure W = Writers (structure Before = Before structure S = S val definitions = definitions)
  open Terms S W.K_.P.M.H.Tools.Rules W.K_.P.M Names W.K_.P.M.H CodeNames QuantifierNames ProgramNames ProofNames CheckerNames CorrectNames W.K_.P W.K_ W
  structure Tr = Translator
  type part = Tr.part
  val (self_name, replace_name) = (Tr.self_name, Tr.replace_name)
  val basic_names = self_name :: List.map (fn p : part => #name p) Tr.basic_parts
  fun same_facts _ _ th = th

  (* ---- the parts without recursion ---- *)
  (* what is assumed about the variables for programs, and what is proved about the programs themselves *)
  val basic_assumed = List.map (fn p : part => assumed_law (part_spec (v (#name p)) p)) (Tr.itself_spec :: Tr.basic_parts)
  fun coded_part ({env, commands, ...} : part) = coded (Tr.writer env commands)
  val basic_laws = List.map (fn p : part => law_of_commands (basic_names, basic_assumed, [], same_facts) (#commands p) (part_spec (coded_part p) p)) Tr.basic_parts

  (* ---- the program itself: input (i, p), for each formula p ---- *)
  val self = v self_name
  val itself_named = Tr.itself_program (fn p : part => Any (v (#name p)))
  val does_itself = does (coded itself_named, self)
  (* p, a pattern: for all i the program writes a proof of the facts about i and p *)
  fun itself_makes (i, p) = List.map (Tr.put [("i", i), ("p", p)]) (#makes Tr.itself_spec)
  val i0 = "j0"                                            (* no rule has a variable with this name *)
  fun works_spec p = {vars = [i0], f = self, env = D (X self_name, D (X i0, p)), needs = [], extra = no_extra, makes = itself_makes (X i0, p)}
  fun works p = law_formula (works_spec p)
  (* for each part: its variables without i, and what is assumed: some variables are different, and that the program works for the parts of p *)
  fun differ (a, b) = Not (Equal (v a, v b))
  val [part_bottom, part_ii, part_ib, part_ai, part_ab, part_to, part_all_i, part_all_k] = Tr.itself_parts
  fun branch_spec f (p : part, extra) =
    let val {vars, env, needs, makes, ...} = part_spec f p in {vars = vars, f = f, env = env, needs = needs, extra = fn (_ : term) => extra, makes = makes} end
  val (wp, wq) = (works (X "p"), works (X "q"))
  val itself_branches = [(part_bottom, []), (part_ii, []), (part_ib, [differ ("b", "i")]), (part_ai, [differ ("a", "i")]),
    (part_ab, [differ ("a", "i"), differ ("b", "i")]), (part_to, [wp, wq]), (part_all_i, [wp]), (part_all_k, [differ ("k", "i"), wp])]
  fun branch_law names laws (p : part, extra) =
    let val differ = List.mapPartial (fn h => case h of Implies (Defined _, False) => SOME (assume h) | _ => NONE) extra
    in law_of_commands (names, laws, differ, same_facts) (#commands p) (branch_spec (coded_part p) (p, extra)) end
  val itself_laws = List.map (branch_law [self_name] (List.map (assumed_law o works_spec o X) ["p", "q"])) itself_branches

  (* a program that chooses between parts, for one input: the result of the part gives the result of the whole. f: the name of the whole.
     known: what is known about the variables: that they are sets, or different, and what the part needs *)
  fun chosen (f, program, does_f, names) (spec as {vars, env, makes, ...}, branch) known =
    let
      val e = value env
      val th = values (assume (law_formula spec)) (List.map v vars @ [sv, yv])
      val hyps = law_hyps spec (sv, yv)
      val th = cut (List.map (fn h => by known h) hyps) th
      val makes = List.map value makes
      val all = (v branch, e, sv, yv, makes)
    in open_result all (is (result_formula all) th) (fn (s1, y1) => fn a :: b :: c :: run :: rest =>
         let
           val input = Pair_tree (env_tree env, Set_tree sv)
           val (_, th) = run_program {known = a :: known @ List.map (assume o Set o v) names @ digits_sets, unfold = fn _ => fn _ => fn _ => (Set_tree s1, run)}
             (List.map (Any o v) names) program input
           val run = cut [th] (values (assume does_f) [Ordered (e, sv), s1])
         in has_result (v f, e, sv, yv, makes) (s1, y1) (a :: b :: c :: run :: rest) end
       | _ => raise Fail "chosen") end
  (* the laws of the parts are assumed for their names. known: the variables of p are sets, and the program works for its parts *)
  val basic_hyps = [Set sv, Set yv, correct (sv, yv)]
  fun itself_result p = result_formula (self, value (D (X self_name, D (X "i", p))), sv, yv, List.map value (itself_makes (X "i", p)))
  val itself_names = self_name :: List.map (fn p : part => #name p) Tr.itself_parts
  fun itself_chosen (p, extra) known =
    chosen (self_name, itself_named, does_itself, itself_names) (branch_spec (v (#name p)) (p, extra), #name p) (known @ List.map assume (Set (v "i") :: basic_hyps))
  fun works_from p th = is (works p) (close ["i", "tr.s", "tr.y"] (given (Set (v "i") :: basic_hyps) (is (itself_result p) th)))
  (* the cases for p: the conditions, equations or that two variables are different *)
  fun by_part known p (branch, conditions) =
    let
      val here = List.map assume conditions
      val equal = List.mapPartial (fn h => case statement h of Defined _ => SOME (Q.symmetric h) | _ => NONE) here
    in given conditions (Q.replace equal (itself_chosen branch (here @ known)) (itself_result p)) end
  val [b_bottom, b_ii, b_ib, b_ai, b_ab, b_to, b_all_i, b_all_k] = itself_branches
  fun member p q = C (3, D (p, q))
  fun same (a, b) = Equal (v a, v b)
  fun sets_known xs = List.map (assume o Set o v) xs
  val works_bottom = works_from Tr.bottom (itself_chosen b_bottom [])
  val works_member =                                       (* a, b *)
    let
      val p = member (X "a") (X "b")
      val (yes, no) = (fn x => same (x, "i"), fn x => differ (x, "i"))
      val cases = List.map (by_part (sets_known ["a", "b"]) p)
        [(b_ii, [yes "a", yes "b"]), (b_ib, [yes "a", no "b"]), (b_ai, [no "a", yes "b"]), (b_ab, [no "a", no "b"])]
    in close ["a", "b"] (given [Set (v "a"), Set (v "b")] (works_from p (by cases (itself_result p)))) end
  val works_to =                                           (* p, q *)
    let val hyps = [Set (v "p"), Set (v "q"), wp, wq]
        val p = Tr.to (X "p", X "q")
    in close ["p", "q"] (given hyps (works_from p (itself_chosen b_to (List.map assume hyps)))) end
  val works_all =                                          (* k, p *)
    let val hyps = [Set (v "k"), Set (v "p"), wp]
        val p = Tr.all (X "k", X "p")
        val cases = List.map (by_part (List.map assume hyps) p) [(b_all_i, [same ("k", "i")]), (b_all_k, [differ ("k", "i")])]
    in close ["k", "p"] (given hyps (works_from p (by cases (itself_result p)))) end
  (* ---- if a correct proof has the fact that p is a formula, then the program works for p. By induction over correct proofs ---- *)
  (* facts with different numbers are different: for (m, s) and (n, t), if s and t are sets *)
  fun not_equal (m, s) (n, t) known =
    let val (a, b) = (Ordered (number m, s), Ordered (number n, t))
        val e = Equal (a, b)
        val both = by (pair_parts (number m, s) (number n, t) :: number_set m :: number_set n :: assume e :: known) (Equal (number m, number n))
    in discharge e (if m < n then by [less (m, n), both] False else by [less (n, m), turn both] False) end
  fun fact_parts (C (n, a)) = (n, a) | fact_parts _ = raise Fail "TranslatorCorrect: not a fact"
  (* the variables and the parts of the clause for the rule k in correct_clauses *)
  val (cs, cl) = (v "pf.s", v "pf.l")
  fun clause_parts rules k =
    let val rule as {variables, result, ...} = List.nth (rules, k) : rule
    in {step = Ordered (Tr.digits_term k, value (Tr.tuple (List.map X variables))), result = value result, rule = rule} end
  (* what is known in an induction over correct proofs for the clause of the rule k: the side condition, and more *)
  fun clause_known rules k known =
    let val {rule = {variables, different, premises, ...}, ...} = clause_parts rules k
        fun this p = by known p
    in {sets = List.map (fn x => this (Set (v x))) variables, s_set = this (Set cs), l_set = this (Set cl),
        differ = List.map (fn (a, b) => this (Not (Equal (value a, value b)))) different, premises = List.map (fn a => (a, this (occ (value a, cl)))) premises} end
  (* the sets for the pair of the longer lists *)
  fun longer_sets rules k {sets, s_set, l_set, differ, premises} =
    let val {step, result, rule} = clause_parts rules k
        val step_set = by [pair_set (Tr.digits_term k, value (Tr.tuple (List.map X (#variables rule)))), digits_set k,
          set_of_value sets (Tr.tuple (List.map X (#variables rule)))] (Set step)
        val r_set = set_of_value sets (#result rule)
    in {step_set = step_set, r_set = r_set,
        s_new = by [code_set 6 [step, cs], step_set, s_set] (Set (Cons (step, cs))),
        l_new = by [code_set 6 [result, cl], r_set, l_set] (Set (Cons (result, cl)))} end
  val tp = v "tr.p"
  fun formula_fact p = value (Tr.is_formula p)
  (* works for the term t, with the bound names of works *)
  fun works_term t = substitute (t, "p", wp)
  fun all_work l = Forall ("tr.p", Implies (Set tp, Implies (occ (Ordered (number 0, tp), l), works_term tp)))
  val formulas_work =
    let
      fun body ts = case ts of [_, l] => all_work l | _ => raise Fail "formulas_work"
      fun empty known =
        let val fact = Ordered (number 0, tp)
            val fact_set = by [pair_set (number 0, tp), number_set 0, assume (Set tp)] (Set fact)
            val h = occ (fact, Nil)
        in to_tuple body [Nil, Nil] [code_set 5 []] (generalisation "tr.p" (given [Set tp, h]
             (by [cut [fact_set] (values Lists_.not_in_nil [fact]), assume h] (works_term tp)))) end
      fun step k known =
        let
          val here = clause_known target_rules k known
          val {l_set, sets, premises, ...} = here
          val {r_set, s_new, l_new, ...} = longer_sets target_rules k here
          val {step, result, rule} = clause_parts target_rules k
          val before_it = from_tuple body [cs, cl] (#s_set here :: l_set :: known)
          val (n, form) = fact_parts (#result rule)
          val fact = Ordered (number 0, tp)
          val tp_set = assume (Set tp)
          val fact_set = by [pair_set (number 0, tp), number_set 0, tp_set] (Set fact)
          val h = occ (fact, Cons (result, cl))
          val either = cut [fact_set, r_set, l_set, assume h] (values Lists_.in_cons [fact, result, cl])
          val e = Equal (fact, result)
          val form_set = set_of_value sets form
          val goal = works_term tp
          val first = if n > 0 then by [not_equal (0, tp) (n, value form) [tp_set, form_set]] (Implies (e, goal))
            else
              let
                (* the program works for a part q of the formula *)
                fun part q = cut [by sets (Set q), by (List.map #2 premises) (occ (Ordered (number 0, q), cl))] (values before_it [q])
                val th = case form of
                    C (0, _) => works_bottom
                  | C (3, D (X a, X b)) => cut [by sets (Set (v a)), by sets (Set (v b))] (values works_member [v a, v b])
                  | C (2, D (X p, X q)) => cut [by sets (Set (v p)), by sets (Set (v q)), part (v p), part (v q)] (values works_to [v p, v q])
                  | C (4, D (X i, X p)) => cut [by sets (Set (v i)), by sets (Set (v p)), part (v p)] (values works_all [v i, v p])
                  | _ => raise Fail "formulas_work"
                val same = by [pair_parts (number 0, tp) (number 0, value form), number_set 0, tp_set, form_set, assume e] (Equal (tp, value form))
              in discharge e (Q.replace [turn same] (is (works_term (value form)) th) goal) end
          val later = by [values before_it [tp], tp_set] (Implies (occ (fact, cl), goal))
        in to_tuple body [Cons (step, cs), Cons (result, cl)] [s_new, l_new]
             (generalisation "tr.p" (given [Set tp, h] (by [either, first, later] goal))) end
    in over_tuples [sv, yv] target body (empty :: List.tabulate (List.length target_rules, step)) end
  (* the program for i and p, for each p that is a formula by what was proved so far *)
  val formulas_law =
    let
      fun body ts = case ts of [_, l] => all_work l | _ => raise Fail "formulas_work"
      val h = correct (sv, yv)
    in discharge h (from_tuple body [sv, yv] (use (assume h) (values formulas_work [Ordered (sv, yv)]) :: List.map assume [Set sv, Set yv])) end
  val itself_works =
    let
      val spec as {vars, ...} = part_spec self Tr.itself_spec
      val hyps = law_hyps spec (sv, yv)
      val known = List.map assume hyps
      val all = cut [by known (correct (sv, yv))] (is (Implies (correct (sv, yv), all_work yv)) formulas_law)
      val th = cut [by known (Set (v "p")), List.last known] (values all [v "p"])
      val th = cut (List.map (fn h => by known h) (Set (v "i") :: basic_hyps)) (values (is (works (X "p")) th) [v "i", sv, yv])
    in with_law spec (is (law_formula spec) (close (vars @ ["tr.s", "tr.y"]) (given hyps th))) end

  (* ---- the program for the rule of replacement: input ((l, (a, b)), (x, y)). L: what the steps in Stage02 proved. inside: all of it
     occurs in y0 too, but not the facts with the number dropped ---- *)
  val rp = v replace_name
  val dropped = R.replaced
  val L = v "pf.l"
  fun is_dropped t = Exists ("tr.d", And (Set (v "tr.d"), Equal (t, Ordered (number dropped, v "tr.d"))))
  fun inside (l, m) = Forall ("tr.t", Implies (Set t1, Implies (occ (t1, l), Or (occ (t1, m), is_dropped t1))))
  val inside_extends =                                     (* l, m, n *)
    let val hyps = [inside (l1, m1), extends (m1, n1)]
    in close ["tr.l", "tr.m", "tr.n"] (given hyps (generalisation "tr.t"
         (by (List.map (fn h => values (assume h) [t1]) hyps) (Implies (Set t1, Implies (occ (t1, l1), Or (occ (t1, n1), is_dropped t1))))))) end
  fun move_inside (y, y1) ext th = if statement th = inside (L, y) then is (inside (L, y1)) (cut [th, ext] (values inside_extends [L, y, y1])) else th
  (* a fact p in l, whose number is not dropped, is in m. known: that its parts are sets *)
  fun kept_fact sets (l, m) p in_l all =
    let
      val t = value p
      val (n, a) = fact_parts p
      val (t_set, a_set) = (set_of_value sets p, set_of_value sets a)
      val not_dropped = discharge (is_dropped t) (take "tr.d'" (assume (is_dropped t)) (fn h =>
        by [not_equal (n, value a) (dropped, v "tr.d'") [and_left h, a_set], h] False))
    in by [cut [t_set, in_l] (values all [t]), not_dropped] (occ (t, m)) end

  (* the program works for x and y *)
  fun replace_env (x, y) = D (X replace_name, D (D (X "l", D (X "a", X "b")), D (x, y)))
  val replace_premises = [Tr.proves (X "l") (Tr.to (X "a", X "b")), Tr.proves (X "l") (Tr.to (X "b", X "a"))]
  fun replaces_spec (x, y) = {vars = [] : string list, f = rp, env = replace_env (x, y), needs = replace_premises, extra = fn y0 => [inside (L, y0)], makes = Tr.replace_makes (x, y)}
  fun replaces xy = law_formula (replaces_spec xy)
  val [p_same, p_here, p_to, p_all] = Tr.replace_parts
  val [xp, xq, xp', xq'] = List.map X ["p", "q", "p'", "q'"]
  val replace_branches = [(p_same, fn _ => [wp]), (p_here, fn _ => []), (p_to, fn y => [replaces (xp, xp'), replaces (xq, xq'), inside (L, y)]),
    (p_all, fn y => [replaces (xp, xp'), inside (L, y)])]
  fun replace_spec f (p : part, extra) =
    let val {vars, env, needs, makes, ...} = part_spec f p in {vars = vars, f = f, env = env, needs = needs, extra = extra, makes = makes} end
  val names = replace_name :: basic_names
  val replace_laws = List.map (fn (branch as (p : part, extra)) =>
    let
      (* in the first part p is a formula only because the program works for it *)
      val {vars, f, env = _, needs, extra = e, makes} = works_spec xp
      val works_here = assumed_law {vars = vars, f = f, env = D (K self, D (X i0, xp)), needs = needs, extra = e, makes = makes}
      val laws = if #name p = #name p_same then works_here :: basic_assumed else List.map (assumed_law o replaces_spec) [(xp, xp'), (xq, xq')] @ basic_assumed
    in law_of_commands (names, laws, [], move_inside) (#commands p) (replace_spec (coded_part p) branch) end) replace_branches

  val replace_named = Tr.replace_program (fn p : part => Any (v (#name p)))
  val does_replace = does (coded replace_named, rp)
  val replace_names = replace_name :: List.map (fn p : part => #name p) Tr.replace_parts
  fun replace_chosen (p, extra) known =
    chosen (replace_name, replace_named, does_replace, replace_names) (replace_spec (v (#name p)) (p, extra), #name p) (known @ List.map assume basic_hyps)
  val [r_same, r_here, r_to, r_all] = replace_branches
  fun replace_result (x, y) = result_formula (rp, value (replace_env (x, y)), sv, yv, List.map value (Tr.replace_makes (x, y)))
  (* a program for its name x in th. proofs: for each assumption of th with this name, the assumption and its proof for the program *)
  fun put_program (x, program) proofs th =
    let
      val hyps = List.filter (free x) (assumptions th)
      fun proof_of h = case List.find (fn (p, _) => p = h) proofs of SOME (_, th) => th | NONE => raise Fail ("put_program: an assumption about " ^ x ^ " has no proof")
      val th = generalisation x (given hyps th)
    in cut (List.map proof_of hyps) (values th [program]) end
  fun set_proof (x, prog) = (Set (v x), prog_set (List.map (assume o Set o v) names @ digits_sets @ numbers) prog)
  fun part_program ({env, commands, ...} : part) = Tr.writer env commands
  (* the names of the parts of the program for replacement are not needed any more *)
  fun without_parts th =
    let
      val th = List.foldl (fn (((p : part, extra), {law, ...} : law), th) =>
          put_program (#name p, coded_part p) [set_proof (#name p, part_program p), (law_formula (replace_spec (v (#name p)) (p, extra)), law)] th)
        (discharge does_replace th) (ListPair.zipEq (replace_branches, replace_laws))
    in case statement th of Implies (does_all, _) => use (assume does_all) th | _ => raise Fail "without_parts" end
  (* for each part a law about the whole program, if the conditions hold *)
  fun case_law (branch as (p : part, extra)) conditions =
    let
      val {vars, needs, makes, ...} = replace_spec (v (#name p)) branch
      val env = #env p
      val hyps = law_hyps (replace_spec (v (#name p)) branch) (sv, yv)
      val all = conditions @ hyps
      val th = without_parts (replace_chosen branch (List.map assume all))
    in close ("pf.l" :: vars @ ["tr.s", "tr.y"]) (given all th) end
  fun differ_patterns (p, q) = Not (Equal (value p, value q))
  val ab = D (X "a", X "b")
  fun other_conditions (x, y) = [differ_patterns (x, y), differ_patterns (D (x, y), ab)]
  val (to_x, to_y) = (Tr.to (xp, xq), Tr.to (xp', xq'))
  val (all_x, all_y) = (Tr.all (X "i", xp), Tr.all (X "i", xp'))
  val law_same = case_law r_same []
  val law_here = case_law r_here [differ ("a", "b")]
  val law_to = case_law r_to (other_conditions (to_x, to_y))
  val law_all = case_law r_all (other_conditions (all_x, all_y))
  (* ---- the whole program, by induction over the correct proofs for the rules of Stage02 ---- *)
  val source_rules = R.stage02_rules
  val c2 = v "tr.c2"
  val source = I.assumed c2 (correct_clauses oc source_rules)
  val (loop_name, step_name) = ("tr.loop", "tr.step")
  val (loop, step_v) = (v loop_name, v step_name)
  val loop_named = Tr.translate_loop (Any step_v)
  val step_named = Tr.step_program Tr.digits_term rp
  val does_loop = does (coded loop_named, loop)
  val does_step = does (coded step_named, step_v)
  val loop_names = loop_name :: step_name :: names

  (* what replacement gives for a fact (l, a, b, x, y) in l0. All this for the variables l, a, b, x, y; l0 is L *)
  val replaced_vars = ["l", "a", "b", "x", "y"]
  val listed_first = [Tr.fact R.list [X "l"], Tr.is_formula (X "a"), Tr.is_formula (X "b")]
  fun ready_parts l0 (x, y) = List.map (fn p => occ (value p, l0)) listed_first @ [works x, works y, substitute (l0, "pf.l", replaces (x, y))]
  fun ready l0 xy = conj (ready_parts l0 xy)
  val (px, py) = (X "x", X "y")
  (* the same, for terms ts at l, a, b, x, y *)
  fun at_terms ts p =
    let val names = List.map (fn x => "tr.at." ^ x) replaced_vars
        val p = List.foldl (fn ((x, z), p) => substitute (v z, x, p)) p (ListPair.zipEq (replaced_vars, names))
    in List.foldl (fn ((t, z), p) => substitute (t, z, p)) p (ListPair.zipEq (ts, names)) end
  val vs = List.map (fn x => "tr.v." ^ x) replaced_vars
  (* first the terms, then the list, since the list may have the variables l, a, ... of a rule *)
  fun ready_at ts l0 = substitute (l0, "pf.l", at_terms ts (ready L (px, py)))
  fun all_ready l0 =
    let val vts = List.map v vs in every vs (chain (List.map Set vts @ [occ (Ordered (number dropped, tuple vts), l0)]) (ready_at vts l0)) end
  (* a translation of the steps s, which prove l0 *)
  fun translation_parts (s, l0) (s1, y1) = [Set s1, Set y1, correct (s1, y1), gives (loop, Ordered (loop, s), s1), inside (l0, y1)]
  fun translated all = Exists (s1_name, Exists (y1_name, conj (translation_parts all (v s1_name, v y1_name))))
  fun has_translation all (s1, y1) ths =
    let val body = translation_parts all
        val th = witness (y1, y1_name, conj (body (s1, v y1_name))) (is (conj (body (s1, y1))) (join ths))
    in is (translated all) (witness (s1, s1_name, Exists (y1_name, conj (body (v s1_name, v y1_name)))) th) end
  fun open_translation all th proof =
    let val (s1, y1) = new_pair ()
    in take s1 th (fn h => take y1 h (fn h =>
         let val ps = translation_parts all (v s1, v y1)
         in proof (v s1, v y1) (ListPair.mapEq (fn (p, th) => is p th) (ps, split h (List.length ps))) end)) end
  fun translation_body ts = case ts of [s, l0] => And (translated (s, l0), all_ready l0) | _ => raise Fail "translation_body"

  (* ---- small laws ---- *)
  val r0 = v "tr.r"
  val r_sets = [Set r0, Set l1, Set m1]
  (* r, l, m: how "inside" goes on when the list gets longer *)
  fun inside_law more (l, m) in_m =
    let
      val hyps = r_sets @ [inside (l1, m1)] @ more
      val known = List.map assume (hyps @ [Set t1])
      val h = occ (t1, Cons (r0, l1))
      val goal = Or (occ (t1, m), is_dropped t1)
      val either = cut [List.nth (known, List.length hyps), assume (Set r0), assume (Set l1), assume h] (values Lists_.in_cons [t1, r0, l1])
      val e = Equal (t1, r0)
      val first = discharge e (Q.replace [turn (assume e)] (in_m known) goal)
      val later = by (values (assume (inside (l1, m1))) [t1] :: (if m = m1 then [] else [Lists_.later_in known (t1, r0, m1)]) @ known) (Implies (occ (t1, l1), goal))
    in close ["tr.r", "tr.l", "tr.m"] (given hyps (is (inside (l, m)) (generalisation "tr.t" (discharge (Set t1) (discharge h (by [either, first, later] goal)))))) end
  val inside_both = inside_law [] (Cons (r0, l1), Cons (r0, m1)) (fn known =>
    by [Lists_.first_in known (r0, m1)] (Or (occ (r0, Cons (r0, m1)), is_dropped r0)))
  val inside_known = let val h = Or (occ (r0, m1), is_dropped r0) in inside_law [h] (Cons (r0, l1), m1) (fn _ => assume h) end
  val inside_shorter =
    let val h = inside (Cons (r0, l1), m1)
        val hyps = [Set r0, Set l1, h]
        val known = List.map assume (hyps @ [Set t1])
    in close ["tr.r", "tr.l", "tr.m"] (given hyps (generalisation "tr.t" (discharge (Set t1)
         (by [values (assume h) [t1], Lists_.later_in known (t1, r0, l1), assume (Set t1)] (Implies (occ (t1, l1), Or (occ (t1, m1), is_dropped t1))))))) end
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
  (* the digits of the rule k are not those of the five new rules *)
  val new_rules = List.tabulate (List.length source_rules - List.length target_rules, fn i => List.length target_rules + i)
  fun other_digits k =
    let
      fun set t = case t of Number n => number_set n | Nothing => no_parts_set
        | Pair_tree (a, b) => by [pair_set (tree_term a, tree_term b), set a, set b] (Set (tree_term t)) | _ => raise Fail "other_digits"
      fun differ (i :: xs) (j :: ys) =
            let val (one, two) = (digits_tree xs, digits_tree ys)
                val e = Equal (tree_term (digits_tree (i :: xs)), tree_term (digits_tree (j :: ys)))
                val both = by (assume e :: pair_parts (number i, tree_term one) (number j, tree_term two) :: List.map set [Number i, Number j, one, two])
                  (And (Equal (number i, number j), Equal (tree_term one, tree_term two)))
            in discharge e (if i < j then by [less (i, j), both] False else if j < i then by [less (j, i), turn (and_left both)] False
                 else use (and_right both) (differ xs ys)) end
        | differ _ _ = raise Fail "other_digits: the same"
    in List.mapPartial (fn j => if j = k then NONE else SOME (is (Not (Equal (Tr.digits_term k, Tr.digits_term j)))
         (differ (digits Tr.width k) (digits Tr.width j)))) new_rules end
  val works_in = is (every ["tr.s", "tr.y"] (chain [Set sv, Set yv, correct (sv, yv)] (all_work yv)))
    (close ["tr.s", "tr.y"] (given [Set sv, Set yv] formulas_law))
  val program_sets = List.map (assume o Set o v) loop_names

  (* ---- the rules 45 to 48: what is ready for x and y. sets, premises: about the variables of the rule and the list L. earlier (p, q): what is
     ready for p and q before this step. works_for p: the program works for the variable p, a formula in L ---- *)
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
      fun parts_of xy = let val ths = split (earlier xy) 6 in (List.take (ths, 3), List.nth (ths, 3), List.nth (ths, 4), List.nth (ths, 5)) end
    in case k - List.length target_rules of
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
  (* ---- one step more ---- *)
  fun runs_loop known (s1, run_rest) steps (s2, run_step) =
    let
      fun unfold _ t _ = if t = loop then (Set_tree s1, run_rest) else (Set_tree s2, run_step)
      val (_, th) = run_program {known = known @ program_sets, unfold = unfold} [Any loop, Any step_v] loop_named (Pair_tree (Program (Any loop), steps))
    in cut [th] (values (assume does_loop) [Ordered (loop, tree_term steps), s2]) end
  fun no_steps _ =
    let
      val (_, th) = run_program {known = program_sets, unfold = no_unfold} [Any loop, Any step_v] loop_named (Pair_tree (Program (Any loop), nil_tree))
      val run = cut [th] (values (assume does_loop) [Ordered (loop, Nil), Nil])
      val nil_set = code_set 5 []
      val pair = by [pair_set (Nil, Nil), nil_set] (Set (Ordered (Nil, Nil)))
      val right = by [List.nth (#closed target, 0), pair] (correct (Nil, Nil))
      val nothing = values Lists_.not_in_nil [t1]
      val ins = generalisation "tr.t" (by [nothing] (Implies (Set t1, Implies (occ (t1, Nil), Or (occ (t1, Nil), is_dropped t1)))))
      val fact = Ordered (number dropped, tuple (List.map v vs))
      val sets = List.map (assume o Set o v) vs
      val fact_set = by (pair_set (number dropped, tuple (List.map v vs)) :: number_set dropped :: tuple_sets (List.map v vs) @ sets) (Set fact)
      val h = occ (fact, Nil)
      val rdy = close vs (given (List.map (Set o v) vs @ [h]) (by [cut [fact_set] (values Lists_.not_in_nil [fact]), assume h] (ready_at (List.map v vs) Nil)))
      val th = and_intro (has_translation (Nil, Nil) (Nil, Nil) [nil_set, nil_set, right, run, ins]) (is (all_ready Nil) rdy)
    in to_tuple translation_body [Nil, Nil] [nil_set] th end
  fun one_step k known =
    let
      val here = clause_known source_rules k known
      val {sets, s_set, l_set, differ, premises} = here
      val {step_set, r_set, s_new, l_new} = longer_sets source_rules k here
      val {step, result, rule} = clause_parts source_rules k
      val (longer_s, longer) = (Cons (step, cs), Cons (result, cl))
      val before_it = from_tuple translation_body [cs, cl] (s_set :: l_set :: known)
      val (rest, ready_before) = (is (translated (cs, cl)) (and_left before_it), is (all_ready cl) (and_right before_it))
      val (n, parts) = fact_parts (#result rule)
      val parts_set = set_of_value sets parts
      val first_new = List.length target_rules
      val one = Pair_tree (Set_tree (Tr.digits_term k), env_tree (Tr.tuple (List.map X (#variables rule))))
      val steps = cons_tree (one, Set_tree cs)
      val base = s_set :: step_set :: sets @ digits_sets @ other_digits k
      (* the translation *)
      val th = open_translation (cs, cl) rest (fn (s1, y1) => fn ths =>
        let
          val [s1_set, y1_set, right, run_rest, ins] = ths
          fun in_y1 (p, in_l) = (p, kept_fact sets (cl, y1) p in_l ins)
          (* the step program gives s2 for this step and s1. inner: the result of the program for replacement *)
          fun result_is (s2, s2_set, inner) more =
            let
              val known = s1_set :: s2_set :: base
              val (_, th) = run_program {known = known @ program_sets, unfold = fn _ => fn _ => fn _ => (Set_tree s2, inner ())} [Any rp] step_named (Pair_tree (one, Set_tree s1))
              val run_step = is (gives (step_v, Ordered (step, s1), s2)) (cut [th] (values (assume does_step) [Ordered (step, s1), s2]))
              val run = runs_loop known (s1, run_rest) steps (s2, run_step)
            in s2_set :: more (is (gives (loop, Ordered (loop, longer_s), s2)) run) end
          fun nothing () = raise Fail "one_step"
          fun whole (s2, y2) ths = has_translation (longer_s, longer) (s2, y2) ths
        in
          if k < first_new then
            let
              val law = values (step_law k) (List.map v (#variables rule) @ [s1, y1])
              val law = cut (sets @ [s1_set, y1_set] @ differ @ List.map (#2 o in_y1) premises @ [right]) law
              val (s2, y2) = (Cons (step, s1), Cons (result, y1))
              val [s2_set, y2_set, right2, _, _] = split law 5
              val ins2 = cut [r_set, l_set, y1_set, ins] (values inside_both [result, cl, y1])
            in whole (s2, y2) (result_is (s2, is (Set s2) s2_set, nothing) (fn run => [y2_set, right2, run, ins2])) end
          else if k < first_new + 4 then
            let
              val d = value parts
              val gone = witness (d, "tr.d", And (Set (v "tr.d"), Equal (result, Ordered (number dropped, v "tr.d")))) (by [parts_set, Q.reflexive result] (And (Set d, Equal (result, result))))
              val gone = by [is (is_dropped result) gone] (Or (occ (result, y1), is_dropped result))
              val ins2 = cut [r_set, l_set, y1_set, ins, gone] (values inside_known [result, cl, y1])
            in whole (s1, y1) (result_is (s1, s1_set, nothing) (fn run => [y1_set, right, run, ins2])) end
          else
            let
              val [_, one_way, back] = premises
              val here = cut (List.map (fn x => by sets (Set (v x))) ["l", "a", "b", "p", "p'"] @ [#2 (hd premises)]) (values ready_before (List.map v ["l", "a", "b", "p", "p'"]))
              val program = List.last (split (is (ready cl (xp, xp')) here) 6)
              val th = cut ([s1_set, y1_set, right] @ List.map (#2 o in_y1) [one_way, back] @ [ins]) (values program [s1, y1])
              val all = (rp, value (replace_env (xp, xp')), s1, y1, List.map value (Tr.replace_makes (xp, xp')))
            in open_result all (is (result_formula all) th) (fn (s2, y2) => fn ths =>
                 let
                   val s2_set :: y2_set :: right2 :: run2 :: ext :: [_, _, _, new, _] = ths
                   val ins1 = cut [ins, ext] (values inside_extends [cl, y1, y2])
                   val ins2 = cut [r_set, l_set, y2_set, ins1, by [new] (Or (occ (result, y2), is_dropped result))] (values inside_known [result, cl, y2])
                 in whole (s2, y2) (result_is (s2, s2_set, fn () => run2) (fn run => [y2_set, right2, run, ins2])) end) end
        end)
      (* what is ready for the longer list *)
      val vts = List.map v vs
      val fact = Ordered (number dropped, tuple vts)
      val v_sets = List.map (assume o Set) vts
      val fact_set = by (pair_set (number dropped, tuple vts) :: number_set dropped :: tuple_sets vts @ v_sets) (Set fact)
      val h = occ (fact, longer)
      val goal = ready_at vts longer
      val either = cut [fact_set, r_set, l_set, assume h] (values Lists_.in_cons [fact, result, cl])
      val e = Equal (fact, result)
      fun for_longer ts t_sets th = cut (t_sets @ [r_set, l_set, th]) (values ready_longer (ts @ [result, cl]))
      val later = let val h = occ (fact, cl) in discharge h (is goal (for_longer vts v_sets (cut (v_sets @ [assume h]) (values ready_before vts)))) end
      val first =
        if n <> dropped then by [not_equal (dropped, tuple vts) (n, value parts) [by (tuple_sets vts @ v_sets) (Set (tuple vts)), parts_set]] (Implies (e, goal))
        else
          let
            fun list_of 1 a = [a] | list_of i (D (a, b)) = a :: list_of (i - 1) b | list_of _ _ = raise Fail "one_step"
            val patterns = list_of 5 parts
            val ts = List.map value patterns
            val t_sets = List.map (set_of_value sets) patterns
            fun earlier (p, q) =
              let val ps = List.map X ["l", "a", "b"] @ [p, q]
                  val in_l = by (List.map #2 premises) (occ (value (Tr.fact dropped ps), cl))
              in is (ready cl (p, q)) (cut (List.map (set_of_value sets) ps @ [in_l]) (values ready_before (List.map value ps))) end
            (* p is a formula in L, so in its translation, so the program works for it *)
            fun works_for p = open_translation (cs, cl) rest (fn (s1, y1) => fn ths =>
              let val [s1_set, y1_set, right, _, ins] = ths
                  val there = kept_fact sets (cl, y1) (Tr.is_formula p) (by (List.map #2 premises) (occ (value (Tr.is_formula p), cl))) ins
              in is (works p) (cut [set_of_value sets p, there] (values (cut [s1_set, y1_set, right] (values works_in [s1, y1])) [value p])) end)
            val th = for_longer ts t_sets (new_ready k sets (List.map #2 premises) earlier works_for)
            val both = by (pair_parts (number dropped, tuple vts) (number dropped, tuple ts) :: number_set dropped :: assume e :: tuple_sets vts @ tuple_sets ts @ v_sets @ t_sets)
              (Equal (tuple vts, tuple ts))
            val equal = List.map (fn (x, t) => by (both :: tuple_parts vts ts @ tuple_sets vts @ tuple_sets ts @ v_sets @ t_sets) (Equal (x, t))) (ListPair.zipEq (vts, ts))
          in discharge e (Q.replace (List.map turn equal) (is (ready_at ts longer) th) goal) end
      val all = close vs (given (List.map Set vts @ [h]) (by [either, first, later] goal))
    in to_tuple translation_body [longer_s, longer] [s_new, l_new] (and_intro th (is (all_ready longer) all)) end
  val all_steps = over_tuples [sv, yv] source translation_body (no_steps :: List.tabulate (List.length source_rules, one_step))
  (* ---- the programs for their names ---- *)
  (* x: what p does is what p does *)
  fun does_itself_too p = let val h = gives (p, v "m.x", v "m.y") in close ["m.x", "m.y"] (discharge h (assume h)) end
  fun set_of_program prog = prog_set (program_sets @ digits_sets @ numbers) prog
  (* prog for the name x, if th assumes only that x is a set, and does (prog, x) *)
  fun put_does (x, prog) th =
    let val p = coded prog
    in put_program (x, p) [(Set (v x), set_of_program prog), (does (p, v x), does_itself_too p)] th end
  val itself_full = Tr.itself_program part_program
  fun without_itself_parts th =
    let
      val th = List.foldl (fn (((p : part, extra), {law, ...} : law), th) =>
          put_program (#name p, coded_part p) [set_proof (#name p, part_program p), (law_formula (branch_spec (v (#name p)) (p, extra)), law)] th)
        (discharge does_itself th) (ListPair.zipEq (itself_branches, itself_laws))
    in case statement th of Implies (does_all, _) => use (assume does_all) th | _ => raise Fail "without_itself_parts" end
  fun without_names th =
    let
      val th = put_does (replace_name, Tr.replace_program part_program) (put_does (step_name, step_named) (put_does (loop_name, loop_named) th))
      val th = List.foldl (fn ((p : part, {law, ...} : law), th) =>
          put_program (#name p, coded_part p) [set_proof (#name p, part_program p), (law_formula (part_spec (v (#name p)) p), law)] th)
        th (List.rev (ListPair.zipEq (Tr.basic_parts, basic_laws)))
      val h = law_formula (part_spec self Tr.itself_spec)
    in put_does (self_name, itself_full) (without_itself_parts (use (is h (#law itself_works)) (discharge h th))) end

  (* ---- the theorem ---- *)
  (* s, l: for a correct proof s of what is in l, by the rules of Stage02, the program gives steps s1 that are a correct proof by the rules of
     Stage01 of what is in some list y1, and all of l is in y1 but the facts "y is x with some a replaced by b" *)
  val (all_s, all_l) = (v "tr.steps", v "tr.facts")       (* sv and yv are bound in the laws *)
  fun conclusion (translator, results, correct_source, correct_target, listed_in) =
    let
      fun occ (t, l) = In (Ordered (t, l), listed_in)
      val all_in = Forall ("tr.t", Implies (Set t1, Implies (occ (t1, all_l), Or (occ (t1, v y1_name), is_dropped t1))))
      val (s1, y1) = (v s1_name, v y1_name)
    in every ["tr.steps", "tr.facts"] (chain [Set all_s, Set all_l, In (Ordered (all_s, all_l), correct_source)]
         (Exists (s1_name, Exists (y1_name, conj [Set s1, Set y1, In (Ordered (s1, y1), correct_target), In (Triple (translator, all_s, s1), results), all_in])))) end
  val translator_statement = conclusion (coded Tr.translator, Results, CorrectSteps source_rules, CorrectSteps target_rules, Listed)
  val translator_correct =
    let
      val hyps = [Set all_s, Set all_l, In (Ordered (all_s, all_l), c2)]
      val known = List.map assume hyps
      val both = from_tuple translation_body [all_s, all_l] (use (List.last known) (values all_steps [Ordered (all_s, all_l)]) :: known)
      val start = again (Const loop, Input)
      val th = open_translation (all_s, all_l) (is (translated (all_s, all_l)) (and_left both)) (fn (s1, y1) => fn ths =>
        let
          val [s1_set, y1_set, right, run, ins] = ths
          val (_, run) = run_program {known = s1_set :: known @ program_sets, unfold = fn _ => fn _ => fn _ => (Set_tree s1, run)} [Any loop] start (Set_tree all_s)
          fun body (s1, y1) = conj [Set s1, Set y1, correct (s1, y1), gives (coded start, all_s, s1), inside (all_l, y1)]
        in witness (s1, s1_name, Exists (y1_name, body (v s1_name, v y1_name))) (witness (y1, y1_name, body (s1, v y1_name)) (join [s1_set, y1_set, right, run, ins])) end)
      val th = without_names (close ["tr.steps", "tr.facts"] (given hyps th))
      val th = about_results th
      val th = List.foldl (fn (m, th) => with_class m th) th (List.map K_.P.M.meaning
        [("tr.cr", Clauses.Least target_clauses, target_clauses),
         ("tr.c2", Clauses.Least (correct_clauses oc source_rules), correct_clauses oc source_rules), ("pf.oc", Listed, listed_clauses)])
    in is translator_statement th end

  (* s, l, x: if s is a correct proof in Stage02 and it proves x, a pair of a list and a formula, then the program gives steps s1 for s, and
     the checker for Stage01 accepts s1 and x is in its result. accepted: what CompleteChecker.accepted_law says about the rules of Stage01 *)
  val x = v "tr.x"
  val x_fact = Ordered (number R.proved, x)
  fun accepted_translation (s1, y1) =
    conj [Set s1, Set y1, In (Triple (coded Tr.translator, all_s, s1), Results), In (Triple (coded (checker target_rules), s1, y1), Results),
      In (Ordered (x_fact, y1), Listed)]
  val kept_statement = every ["tr.steps", "tr.facts", "tr.x"] (chain [Set all_s, Set all_l, Set x, In (Ordered (all_s, all_l), CorrectSteps source_rules),
      In (Ordered (x_fact, all_l), Listed)] (Exists (s1_name, Exists (y1_name, accepted_translation (v s1_name, v y1_name)))))
  fun theorems_kept accepted =
    let
      val hyps = [Set all_s, Set all_l, Set x, In (Ordered (all_s, all_l), CorrectSteps source_rules), In (Ordered (x_fact, all_l), Listed)]
      val known = List.map assume hyps
      val th = cut [hd known, List.nth (known, 1), List.nth (known, 3)] (values translator_correct [all_s, all_l])
      val fact_set = by [pair_set (number R.proved, x), number_set R.proved, assume (Set x)] (Set x_fact)
      val (s1, y1) = new_pair ()
      val th = take s1 th (fn h => take y1 h (fn h =>
        let
          val [s1_set, y1_set, right, run, all_in] = split h 5
          val (s1, y1) = (v s1, v y1)
          val runs = cut [s1_set, y1_set, right] (values accepted [s1, y1])
          val not_dropped = discharge (is_dropped x_fact) (take "tr.d'" (assume (is_dropped x_fact)) (fn h =>
            by [not_equal (R.proved, x) (dropped, v "tr.d'") [and_left h, assume (Set x)], h] False))
          val there = by [cut [fact_set, List.last known] (values all_in [x_fact]), not_dropped] (In (Ordered (x_fact, y1), Listed))
          val all = is (accepted_translation (s1, y1)) (join [s1_set, y1_set, run, runs, there])
        in witness (s1, s1_name, Exists (y1_name, accepted_translation (v s1_name, v y1_name))) (witness (y1, y1_name, accepted_translation (s1, v y1_name)) all) end))
    in is kept_statement (close ["tr.steps", "tr.facts", "tr.x"] (given hyps th)) end
end;
