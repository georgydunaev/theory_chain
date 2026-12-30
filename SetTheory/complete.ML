(* theory_chain/SetTheory/complete.ML: the checker accepts a proof of each code that follows from its rules, proved in Stage04. Load
   after checker.ML and correct_proofs.ML. Untrusted: each step is made by S.

   checker.ML proves that all codes in the result of the checker follow from the rules. Here is the reverse. By proof_lists.ML each
   code that follows occurs in a proof list. Each proof list is what a correct list of steps proves (correct_proofs.ML), and for a
   correct list of steps this is also the result of the checker. The programs are large terms, so the proofs are for variables in their place, as in Checker.checker_result. *)
functor CompleteChecker (structure Before : STAGE03 structure S : STAGE04 where type stage03 = Before.theorem
                         val definitions : Kernel.theorem list) =
struct
  structure C = Checker (structure Before = Before structure S = S val definitions = definitions)
  open Terms S C.P.M.H.Tools.Rules C.P.M Names C.P.M.H CodeNames QuantifierNames ProgramNames ProofNames CheckerNames CorrectNames C.P C
  fun apply hyps ts th = List.foldl (fn (h, th) => use h th) (values th ts) hyps
  val sets_known = [assume (Set lookup), assume (Set step_var), assume (Set loop_var)]
  fun variable x = Set_tree (v x)

  (* ---- if x occurs in l, then look finds it ---- *)
  fun look_input (x, l) = Pair_tree (Program (Any lookup), Pair_tree (x, l))
  fun found (x, l) = gives (lookup, tree_term (look_input (x, l)), yes)
  val does_look = does (coded look, lookup)
  val look_finds =
    let
      fun body ts = case ts of [x, l] => gives (lookup, Ordered (lookup, Ordered (x, l)), yes) | _ => raise Fail "look_finds"
      val [p, q, l] = List.map variable ["p", "q", "l"]
      fun at_first known =                                 (* p occurs in cons (p, l) *)
        let val input = look_input (p, cons_tree (p, l))
            val (_, th) = run_program {known = known @ numbers, unfold = fn _ => fn _ => fn _ => raise Fail "look_finds"} [Any lookup] look input
        in apply [th] [tree_term input, yes] (assume does_look) end
      fun sets known names = sets_known @ List.map (fn x => by known (Set (v x))) names
      fun set_of_cons known (x, l) = by (code_set 6 [tree_term x, tree_term l] :: known) (Set (Cons (tree_term x, tree_term l))) :: known
      fun first known =
        let val known = sets known ["p", "l"]
        in to_tuple body [tree_term p, Cons (v "p", v "l")] (set_of_cons known (p, l)) (is (body [v "p", Cons (v "p", v "l")]) (at_first known)) end
      fun second known =
        let
          val inner = from_tuple body [tree_term p, tree_term l] known
          val known = sets known ["p", "q", "l"]
          val e = Equal (tree_term p, tree_term q)
          val goal = body [tree_term p, tree_term (cons_tree (q, l))]
          val here = discharge e (Q.replace [assume e] (at_first known) goal)
          val input = look_input (p, cons_tree (q, l))
          val (_, th) = run_program {known = assume (Not e) :: known @ numbers, unfold = fn _ => fn _ => fn _ => (Number 1, inner)} [Any lookup] look input
          val later = discharge (Not e) (is goal (apply [th] [tree_term input, yes] (assume does_look)))
        in to_tuple body [tree_term p, Cons (v "q", v "l")] (set_of_cons known (q, l)) (is (body [v "p", Cons (v "q", v "l")]) (by [here, later] goal)) end
      val th = over_tuples [v "x", v "l"] listed body [first, second]
      val h = In (Ordered (v "x", v "l"), oc)
      val hyps = [Set (v "x"), Set (v "l"), h]
    in close ["x", "l"] (given hyps (from_tuple body [v "x", v "l"] (use (assume h) (values th [Ordered (v "x", v "l")]) :: List.map assume hyps))) end

  (* ---- the program for the rule k does its work: the premises occur in l, and its result is the longer list ---- *)
  fun rule_tree a = case a of
      X x => variable x | K t => if t = No_parts then Nothing else Set_tree t
    | D (a, b) => Pair_tree (rule_tree a, rule_tree b) | C (n, a) => Pair_tree (Number n, rule_tree a)
  (* known: theorems about the variables of the rule, that they are sets, and those that are different, and that l is a set.
     occurring: for each premise that it occurs in l *)
  fun rule_runs (rule as {variables, premises, ...} : rule) l known occurring =
    let
      val all = sets_known @ known
      fun unfold _ x =
        case x of
          Pair_tree (_, Pair_tree (a, l)) =>
            let val (at, lt) = (tree_term a, tree_term l)
                val h = In (Ordered (at, lt), oc)
            in (Number 1, apply [N_set at h, by known (Set lt), by occurring h] [at, lt] look_finds) end
        | _ => raise Fail "rule_runs"
      (* a premise is a set, because it is the first part of a pair that is one: here it is made from its parts *)
      and N_set t h = by occurring (Set t)
      val a = tuple_tree (List.map variable variables)
      val prog = rule_program_with lookup rule
      val numbers = numbers_in [rule]
    in fn ds => run_program {known = all @ numbers, unfold = fn _ => unfold} [Any lookup] prog (input_of (ds, a, l)) end

  (* for each x that follows from the rules there are sets s and y: y is the result of the checker for the steps s, and x occurs in y *)
  fun accepted_by rules (result, listed_in) x =
    let val (s, y) = (v "m.s", v "m.y")
    in Exists ("m.y", Exists ("m.s", And (Set y, And (Set s, And (In (Triple (coded (checker rules), s, y), result), In (Ordered (x, y), listed_in)))))) end
  fun proved_is_checked rules =
    Forall ("m.x", Implies (In (v "m.x", Clauses.Least (List.map rule_clause rules)), accepted_by rules (Results, Listed) (v "m.x")))
  (* s, l: the checker gives l for the steps s, if the steps are correct and prove l *)
  fun correct_is_accepted rules =
    let val (s, l) = (v "m.s", v "m.y")
    in every ["m.s", "m.y"] (chain [Set s, Set l, In (Ordered (s, l), CorrectSteps rules)] (In (Triple (coded (checker rules), s, l), Results))) end
  fun accepted_law rules =
    let
      val cd = v "pf.d"
      val step_clauses = correct_clauses oc rules
      val correct = I.assumed cd step_clauses
      val w = width rules
      val numbers_here = numbers
      val programs = rule_programs rules
      fun rule_of k = rule_program_with lookup (List.nth (rules, k))
      fun digits_of k = digits_tree (digits w k)
      (* ---- the program for all rules does what the program for the rule k does ---- *)
      val names = ["m.a", "m.l", "m.y"]
      val [a, l, y] = List.map v names
      (* c, d: if the digit i is b, then choose i (c, d) does what c or d does. For any other digits *)
      val digit_names = List.tabulate (w, fn i => "m.d" ^ Int.toString i)
      fun choice (i, b) =
        let
          val (c, d) = (v "m.c", v "m.d")
          val others = List.filter (fn x => x <> "m.d" ^ Int.toString i) digit_names
          val ds = List.foldr (fn (x, t) => Pair_tree (if x = "m.d" ^ Int.toString i then Number b else variable x, t)) Nothing digit_names
          val input = input_of (ds, Set_tree a, Set_tree l)
          val h = gives (if b = 0 then c else d, tree_term input, y)
          val hyps = List.map Set (List.map v others @ [a, l, y])
          val (_, th) = run_program {known = List.map assume (hyps @ [Set c, Set d, h]) @ numbers_here, unfold = fn _ => fn _ => fn _ => (Set_tree y, assume h)} []
            (choose i (Any c, Any d)) input
        in (others, close (others @ names @ ["m.c", "m.d"]) (given (hyps @ [Set c, Set d, h]) th)) end
      val choice_laws = List.tabulate (w, fn i => (choice (i, 0), choice (i, 1)))
      (* the parts of the program for all rules have names too, so that no term here is large. A name is the first digits of the numbers of the
         rules in this part, and step_var is the name of the whole. This is a part of the program, if its own parts have names *)
      fun part_name digits = if List.null digits then step_var else v ("m.q" ^ String.concat (List.map Int.toString (List.rev digits)))
      fun is_part digits p = Equal (part_name digits, case p of
        Two {i, ...} => coded (choose i (Any (part_name (0 :: digits)), Any (part_name (1 :: digits)))) | _ => #1 (program_of p))
      fun step_does k =
        let
          val ds = digits w k
          val input = input_of (digits_of k, Set_tree a, Set_tree l)
          val sets = List.map (assume o Set) [a, l, y]
          val h = gives (coded (rule_of k), tree_term input, y)
          fun up digits p =
            let val th = case p of
                  Two {i, first, second, ...} =>
                    let
                      val b = List.nth (ds, i)
                      val (_, law) = (if b = 0 then #1 else #2) (List.nth (choice_laws, i))
                      val others = List.take (ds, i) @ List.drop (ds, i + 1)
                      val (c, d) = (part_name (0 :: digits), part_name (1 :: digits))
                    in apply (List.map number_set others @ sets @ [assume (Set c), assume (Set d), up (b :: digits) (if b = 0 then first else second)])
                         (List.map number others @ [a, l, y, c, d]) law end
                | _ => assume h
            in Q.replace [Q.symmetric (assume (is_part digits p))] th (gives (part_name digits, tree_term input, y)) end
        in close names (given (List.map Set [a, l, y] @ [h]) (up [] programs)) end
      (* put h in for the first premise of th *)
      fun cut (h, th) = case statement th of
          Implies (p, _) => use (if statement h = p then h else is p h) th | _ => raise Fail "complete"
      (* th without the names of the parts: first the smallest parts are put in. above: what th assumes about the part that contains
         this one *)
      fun without_names digits p (above, th) =
        let
          val (own, th) = case p of
              Two {first, second, ...} => without_names (1 :: digits) second (without_names (0 :: digits) first (is_part digits p, th))
            | _ => (is_part digits p, th)
          val name = case part_name digits of Variable x => x | _ => raise Fail "complete"
          val (prog, is_set) = program_of p
          val th = cut (is_set, values (generalisation name (given [Set (v name), above, own] th)) [prog])
          val above = case statement th of Implies (above, _) => above | _ => raise Fail "complete"
        in (above, cut (Q.reflexive prog, use (assume above) th)) end
      (* what is assumed for the variables *)
      val rule_numbers = List.tabulate (List.length rules, fn k => k)
      val does_loop = does (coded (loop_with (Any step_var)), loop_var)
      fun does_rule k = does_for (digits_of k) (coded (rule_of k), step_var)

      (* ---- the loop gives what the steps prove ---- *)
      fun loop_gives s z = gives (loop_var, Ordered (loop_var, s), z)
      fun body ts = case ts of [s, z] => loop_gives s z | _ => raise Fail "accepted_law"
      fun loop_runs known inner_step steps =
        let
          val input = Pair_tree (Program (Any loop_var), steps)
          fun unfold t x = if t = loop_var then #1 inner_step else #2 inner_step x
          val (y, th) = run_program {known = sets_known @ known @ numbers_here, unfold = fn _ => unfold} [Any loop_var] (loop_with (Any step_var)) input
        in (y, apply [th] [tree_term input, tree_term y] (assume does_loop)) end
      fun nothing _ =
        let val (_, th) = loop_runs [] ((Nothing, no_parts_set), fn _ => raise Fail "complete") nil_tree
        in to_tuple body [Nil, Nil] [code_set 5 []] (is (loop_gives Nil Nil) th) end
      val (s, l) = (v "pf.s", v "pf.l")
      fun one_step (k, rule as {variables, different, premises, result}) known =
        let
          val sets = List.map (fn x => by known (Set (v x))) variables
          val (s_set, l_set) = (by known (Set s), by known (Set l))
          val inner = from_tuple body [s, l] (s_set :: l_set :: known)
          val differ = List.map (fn (a, b) => by known (Not (Equal (value a, value b)))) different
          fun tree_is_set t = case t of
              Number n => number_set n | Nothing => no_parts_set | Set_tree t => by (l_set :: sets @ numbers_in [rule]) (Set t)
            | Pair_tree (a, b) => by [pair_set (tree_term a, tree_term b), tree_is_set a, tree_is_set b] (Set (tree_term t))
            | Program _ => raise Fail "complete"
          fun value_set a = is (Set (value a)) (tree_is_set (rule_tree a))
          val occurring = List.concat (List.map (fn a => [value_set a, by known (In (Ordered (value a, l), oc))]) premises)
          val values_tree = tuple_tree (List.map variable variables)
          val longer = Cons (value result, l)
          val one = Pair_tree (digits_of k, values_tree)
          val steps = cons_tree (one, Set_tree s)
          fun step_runs x =
            let val (y, th) = rule_runs rule (Set_tree l) (l_set :: sets @ differ) occurring (digits_of k)
            in (y, apply (List.map tree_is_set [values_tree, Set_tree l, y] @ [th]) (List.map tree_term [values_tree, Set_tree l, y]) (assume (does_rule k))) end
          val (_, th) = loop_runs (s_set :: l_set :: sets) ((Set_tree l, is (gives (loop_var, Ordered (loop_var, s), l)) inner), step_runs) steps
          val steps_set = by [code_set 6 [tree_term one, s], s_set, tree_is_set one] (Set (Cons (tree_term one, s)))
          val longer_set = by [code_set 6 [value result, l], value_set result, l_set] (Set longer)
        in to_tuple body [Cons (step_term w (k, rule), s), longer] [steps_set, longer_set] (is (loop_gives (Cons (step_term w (k, rule), s)) longer) th) end
      val all_steps = over_tuples [v "m.s", v "m.y"] correct body (nothing :: List.map one_step (ListPair.zip (rule_numbers, rules)))
      (* the checker starts the loop *)
      val (s, z) = (v "m.s", v "m.y")
      val hyps = [Set s, Set z, In (Ordered (s, z), cd)]
      val start = again (Const loop_var, Input)
      fun checked prog = every ["m.s", "m.y"] (chain hyps (gives (prog, s, z)))
      val all_checked = close ["m.s", "m.y"] (given hyps
        (let
           val known = List.map assume hyps
           val inner = from_tuple body [s, z] (use (List.last known) (values all_steps [Ordered (s, z)]) :: known)
           val (_, th) = run_program {known = known @ sets_known @ numbers_here, unfold = fn _ => fn _ => fn _ => (Set_tree z, inner)} [Any loop_var] start (Set_tree s)
         in th end))
      (* the programs for the variables *)
      val th = List.foldl (fn (k, th) => cut (step_does k, discharge (does_rule k) th)) all_checked rule_numbers
      val loop = coded (loop_with (Any step_var))
      fun trivial p = let val h = gives (p, v "m.x", v "m.y") in close ["m.x", "m.y"] (discharge h (assume h)) end
      val th = List.foldl cut (values (close ["m.lp"] (given [Set loop_var, does_loop] th)) [loop])
        [prog_set (assume (Set step_var) :: numbers_here) (loop_with (Any step_var)), trivial loop]
      val nothing_above = Not False
      val (_, th) = without_names [] programs (nothing_above, th)
      val th = cut (by [] nothing_above, discharge nothing_above th)
      val th = List.foldl cut (values (close ["m.k"] (given [Set lookup, does_look] th)) [Look]) [look_set, trivial Look]
      val Check = coded (checker rules)
      val th = about_results (is (checked Check) th)
      val th = List.foldl (fn (m, th) => with_class m th) th (List.map M.meaning [("pf.d", Clauses.Least step_clauses, step_clauses), ("pf.oc", Listed, listed_clauses)])
    in is (correct_is_accepted rules) th end

  (* for each x that follows from the rules there are correct steps s that prove a list y in which x occurs *)
  fun proved_by_steps rules x =
    let val (s, y) = (v "m.s", v "m.y")
    in Exists ("m.y", Exists ("m.s", And (Set y, And (Set s, And (In (Ordered (s, y), CorrectSteps rules), In (Ordered (x, y), Listed)))))) end
  fun steps_law rules =
    let
      val clauses = List.map rule_clause rules
      val proof_clauses = proof_list_clauses oc clauses
      val lists = I.assumed d proof_clauses
      val cd = v "pf.cd"
      val step_clauses = correct_clauses oc rules
      val correct = I.assumed cd step_clauses
      val w = width rules
      val (s, l) = (v "m.s", v "pf.l")
      fun body z s = And (Set s, In (Ordered (s, z), cd))
      fun has_steps z = Exists ("m.s", body z s)
      fun nothing _ = witness (Nil, "m.s", body Nil s)
        (by [code_set 5 [], List.nth (#closed correct, 0), pair_set (Nil, Nil)] (body Nil Nil))
      fun one_step (k, rule as {variables, premises, result, ...}) known =
        let
          val sets = List.map (fn x => by known (Set (v x))) variables
          val l_set = use (by known (In (l, d))) (set_from d l)
          val numbers_here = numbers_in [rule]
          fun tree_is_set t = case t of
              Number n => number_set n | Nothing => no_parts_set | Set_tree t => by (sets @ numbers_here) (Set t)
            | Pair_tree (a, b) => by [pair_set (tree_term a, tree_term b), tree_is_set a, tree_is_set b] (Set (tree_term t))
            | Program _ => raise Fail "steps_law"
          val one = Pair_tree (digits_tree (digits w k), tuple_tree (List.map variable variables))
          val (step, longer) = (step_term w (k, rule), Cons (value result, l))
          val longer_set = by known (Set longer)
        in take "m.s" (by known (has_steps l)) (fn h =>
             let
               val steps = Cons (step, s)
               val steps_set = by [code_set 6 [step, s], is (Set step) (tree_is_set one), and_left h] (Set steps)
               val pair = by [pair_set (steps, longer), steps_set, longer_set] (Set (Ordered (steps, longer)))
               val th = by (values (List.nth (#closed correct, k + 1)) (List.map v variables @ [s, l]) :: pair :: h :: l_set :: known) (In (Ordered (steps, longer), cd))
             in witness (steps, "m.s", body longer s) (by [steps_set, th] (body longer steps)) end) end
      val all_have_steps = #induction lists ("pf.z", has_steps (v "pf.z")) (ListPair.mapEq (fn (goal, proof) => prove goal proof)
        (#goals lists ("pf.z", has_steps (v "pf.z")), nothing :: List.map one_step (ListPair.zip (List.tabulate (List.length rules, fn k => k), rules))))
      (* x is in a proof list *)
      val (x, z) = (v "m.x", v "m.y")
      val here = Lists_.here
      val {complete, ...} = Lists_.laws clauses
      val hyp = In (x, here)
      fun in_list y = And (In (y, d), In (Ordered (x, y), oc))
      val in_some_list = is (Exists ("m.y", in_list z)) (use (assume hyp) (values (complete ()) [x]))
      val th = close ["m.x"] (discharge hyp (take "m.y" in_some_list (fn h => take "m.s" (use (and_left h) (values all_have_steps [z])) (fn h' =>
        let fun body (y, s) = And (Set y, And (Set s, And (In (Ordered (s, y), cd), In (Ordered (x, y), oc))))
        in witness (z, "m.y", Exists ("m.s", body (z, s))) (witness (s, "m.s", body (z, s))
             (by [use (and_left h) (set_from d z), h, h'] (body (z, s)))) end))))
      val th = List.foldl (fn (m, th) => with_class m th) th (List.map M.meaning
        [("pf.c", Clauses.Least clauses, clauses), ("pf.d", Clauses.Least proof_clauses, proof_clauses),
         ("pf.cd", Clauses.Least step_clauses, step_clauses), ("pf.oc", Listed, listed_clauses)])
    in is (Forall ("m.x", Implies (In (x, Clauses.Least clauses), proved_by_steps rules x))) th end

  (* both together. steps, accepted: the two theorems for these rules *)
  fun complete_from rules (steps, accepted) =
    let
      val (x, s, y) = (v "m.x", v "m.s", v "m.y")
      val hyp = In (x, Clauses.Least (List.map rule_clause rules))
      val some = is (proved_by_steps rules x) (use (assume hyp) (values steps [x]))
      fun body (y, s) = And (Set y, And (Set s, And (In (Triple (coded (checker rules), s, y), Results), In (Ordered (x, y), Listed))))
    in is (proved_is_checked rules) (close ["m.x"] (discharge hyp (take "m.y" some (fn h => take "m.s" h (fn h =>
         witness (y, "m.y", Exists ("m.s", body (y, s))) (witness (s, "m.s", body (y, s)) (by [h, values accepted [s, y]] (body (y, s))))))))) end
  fun complete_law rules = complete_from rules (steps_law rules, accepted_law rules)
end;
