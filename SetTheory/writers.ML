(* theory_chain/SetTheory/writers.ML: tools for proofs in Stage04 that a program which writes steps writes correct ones. Load after
   correct_proofs.ML and translator.ML. Untrusted: each step is made by S.

   The programs are those of translator.ML. A law about such a program says: if the steps so far are correct, and some facts occur in what
   they prove, then the program has a result, the steps in it are correct too, and they prove some new facts. The law of a list of commands
   follows from the rules of the checker and from the laws of the programs that it calls. *)
functor Writers (structure Before : STAGE03 structure S : STAGE04 where type stage03 = Before.theorem
                 val definitions : Kernel.theorem list
                 val target_rules : CheckerNames.rule list) =      (* those of Stage01, or more *)
struct
  structure K_ = Checker (structure Before = Before structure S = S val definitions = definitions)
  structure R = StageRules
  open Terms S K_.P.M.H.Tools.Rules K_.P.M Names K_.P.M.H CodeNames QuantifierNames ProgramNames ProofNames CheckerNames CorrectNames K_.P K_
  type pattern = pattern
  datatype command = datatype Translator.command

  (* ---- the classes, as variables. cr: the correct proofs for target_rules ---- *)
  val cr = v "tr.cr"
  val target_clauses = correct_clauses oc target_rules
  val target = I.assumed cr target_clauses
  fun occ (t, l) = In (Ordered (t, l), oc)
  fun correct (s, y) = In (Ordered (s, y), cr)
  (* what occurs in l occurs in m *)
  fun extends (l, m) = Forall ("tr.t", Implies (Set (v "tr.t"), Implies (occ (v "tr.t", l), occ (v "tr.t", m))))
  fun conj ps = case List.rev ps of last :: rest => List.foldl And last rest | [] => Not False
  fun split th 1 = [th] | split th n = and_left th :: split (and_right th) (n - 1)
  fun join [th] = th | join (th :: ths) = and_intro th (join ths) | join [] = by [] (Not False)

  (* the program f, for the input (e, s), gives steps s1 that are correct and prove y1, where all of y and also makes occur *)
  fun parts_of_result (f, e, s, y, makes) (s1, y1) =
    [Set s1, Set y1, correct (s1, y1), gives (f, Ordered (e, s), s1), extends (y, y1)] @ List.map (fn m => occ (m, y1)) makes
  val (s1_name, y1_name) = ("tr.s1", "tr.y1")
  fun result_formula all = Exists (s1_name, Exists (y1_name, conj (parts_of_result all (v s1_name, v y1_name))))
  fun has_result all (s1, y1) ths =
    let val body = parts_of_result all
        val th = join ths
        val th = witness (y1, y1_name, conj (body (s1, v y1_name))) (is (conj (body (s1, y1))) th)
    in is (result_formula all) (witness (s1, s1_name, Exists (y1_name, conj (body (v s1_name, v y1_name)))) th) end
  val counter = ref 0
  fun new_pair () = (counter := !counter + 1; ("tr.u" ^ Int.toString (!counter), "tr.z" ^ Int.toString (!counter)))
  (* goal from a result: proof (s1, y1) [the parts] *)
  fun open_result (all as (_, _, _, _, makes)) th proof =
    let val (s1, y1) = new_pair ()
    in take s1 th (fn h => take y1 h (fn h =>
         let val ps = parts_of_result all (v s1, v y1)
         in proof (v s1, v y1) (ListPair.mapEq (fn (p, th) => is p th) (ps, split h (List.length ps))) end)) end

  (* ---- laws of extends ---- *)
  val [l1, m1, n1, t1] = List.map v ["tr.l", "tr.m", "tr.n", "tr.t"]
  val extends_itself = close ["tr.l"] (generalisation "tr.t" (by [] (Implies (Set t1, Implies (occ (t1, l1), occ (t1, l1))))))
  val extends_twice =
    let val hyps = [extends (l1, m1), extends (m1, n1)]
    in close ["tr.l", "tr.m", "tr.n"] (given hyps (generalisation "tr.t"
         (by (List.map (fn h => values (assume h) [t1]) hyps) (Implies (Set t1, Implies (occ (t1, l1), occ (t1, n1))))))) end
  val extends_cons =                                       (* x, l *)
    let val x = v "tr.x"
        val sets = [assume (Set x), assume (Set l1), assume (Set t1)]
        val th = by (Lists_.later_in sets (t1, x, l1) :: sets) (Implies (occ (t1, l1), occ (t1, Cons (x, l1))))
    in close ["tr.x", "tr.l"] (given [Set x, Set l1] (generalisation "tr.t" (discharge (Set t1) th))) end
  val first_occurs = let val x = v "tr.x" in close ["tr.x", "tr.l"] (given [Set x, Set l1] (Lists_.first_in [assume (Set x), assume (Set l1)] (x, l1))) end
  fun cut hyps th = List.foldl (fn (h, th) => case statement th of
      Implies (p, _) => use (if statement h = p then h else is p h) th | _ => raise Fail "Writers.cut") th hyps
  fun moved ext t t_set th = cut [t_set, th] (values ext [t])          (* from (t occurs in l) and extends (l, m): it occurs in m *)

  (* ---- patterns ---- *)
  fun variables_in p = case p of X x => [x] | K (Variable x) => [x] | K _ => [] | D (a, b) => variables_in a @ variables_in b | C (_, a) => variables_in a
  fun distinct xs = List.foldl (fn (x, ys) => if List.exists (fn y => y = x) ys then ys else ys @ [x]) [] xs
  fun is_program x = Char.contains x #"."                  (* the names of programs have a point, other variables of patterns have none *)
  fun env_tree p = case p of
      X x => if is_program x then Program (Any (v x)) else Set_tree (v x) | K (Variable x) => Program (Any (v x)) | K _ => Nothing
    | D (a, b) => Pair_tree (env_tree a, env_tree b) | C (n, a) => Pair_tree (Number n, env_tree a)
  (* the value is a set, if the variables are. sets: theorems about these *)
  fun set_of_value sets p = case p of
      X x => by sets (Set (v x)) | K (Variable x) => by sets (Set (v x)) | K _ => no_parts_set
    | D (a, b) => by [pair_set (value a, value b), set_of_value sets a, set_of_value sets b] (Set (value p))
    | C (n, a) => by [pair_set (number n, value a), number_set n, set_of_value sets a] (Set (value p))

  (* ---- what is known about a program that writes steps ----
     for all values of the variables vars and all s, y: if these are sets, s is correct with the result y, the facts in needs occur in y
     and extra y holds, then the program f has a result for (env, s) as above, with the facts in makes *)
  type law = {vars : string list, f : term, env : pattern, needs : pattern list, extra : term -> formula list, makes : pattern list, law : theorem}
  val (sv, yv) = (v "tr.s", v "tr.y")
  fun law_hyps {vars, f, env, needs, extra, makes} (s, y) =
    List.map (Set o v) vars @ [Set s, Set y, correct (s, y)] @ List.map (fn p => occ (value p, y)) needs @ extra y
  fun law_formula (spec as {vars, f, env, needs, extra, makes}) =
    every (vars @ ["tr.s", "tr.y"]) (chain (law_hyps spec (sv, yv)) (result_formula (f, value env, sv, yv, List.map value makes)))
  fun with_law {vars, f, env, needs, extra, makes} th : law =
    {vars = vars, f = f, env = env, needs = needs, extra = extra, makes = makes, law = th}
  fun no_extra (_ : term) = [] : formula list
  (* the law that a part of the program has, where its name is the variable f *)
  fun part_spec f ({env, needs, makes, ...} : Translator.part) =
    {vars = List.filter (not o is_program) (distinct (variables_in env)), f = f, env = env, needs = needs, extra = no_extra, makes = makes}
  fun match vars pattern actual found =
    case (pattern, actual) of
      (X x, _) => if List.exists (fn y => y = x) vars then
            (case List.find (fn (y, _) => y = x) found of SOME (_, a) => if a = actual then SOME found else NONE | NONE => SOME ((x, actual) :: found))
          else if pattern = actual then SOME found else NONE
    | (K s, K t) => if s = t then SOME found else NONE
    | (D (a, b), D (a', b')) => (case match vars a a' found of SOME found => match vars b b' found | NONE => NONE)
    | (C (n, a), C (m, b)) => if n = m then match vars a b found else NONE
    | _ => NONE

  (* ---- a list of commands: the proof of its result. sets: that the variables are sets. laws: for the programs that are called, also for
     a program that calls itself. state: the steps s so far, with what is known: which facts occur in y ---- *)
  (* f, g, e, s, s1, s2: first f, then g *)
  val then_law =
    let
      val [f, g, e, s, s1, s2] = List.map v ["tr.f", "tr.g", "tr.e", "tr.s", "tr.a", "tr.b"]
      val hyps = List.map Set [f, g, e, s, s1, s2] @ [gives (f, Ordered (e, s), s1), gives (g, Ordered (e, s1), s2)]
      fun unfold _ t _ = if t = f then (Set_tree s1, assume (List.nth (hyps, 6))) else (Set_tree s2, assume (List.nth (hyps, 7)))
      val (_, th) = run_program {known = List.map (assume o Set) [f, g, e, s, s1, s2], unfold = unfold} [] (Seq (Both (Fst, Any f), Any g))
        (Pair_tree (Set_tree e, Set_tree s))
    in close ["tr.f", "tr.g", "tr.e", "tr.s", "tr.a", "tr.b"] (given hyps th) end
  type state = {s : term, y : term, s_set : theorem, y_set : theorem, correct : theorem, have : (pattern * theorem) list, extra : theorem list}
  fun has ({have, ...} : state) p =
    case List.find (fn (q, _) => p = q) have of SOME (_, th) => th | NONE => raise Fail "Writers: a fact is not there"
  (* digits_sets: the digits of the numbers of the rules are sets *)
  val digits_sets = List.tabulate (List.length R.stage02_rules, fn k =>
    let fun set t = case t of Number n => number_set n | Nothing => no_parts_set
              | Pair_tree (a, b) => by [pair_set (tree_term a, tree_term b), set a, set b] (Set (tree_term t)) | _ => raise Fail "digits"
        val t = digits_tree (digits Translator.width k)
    in is (Set (Translator.digits_term k)) (set t) end)
  fun digits_set k = List.nth (digits_sets, k)
  (* the correct proofs with one more step by the rule k: variables, s, l *)
  fun step_law_of (d : I.definition) c rules k =
    let
      val {variables, different, premises, result} : rule = List.nth (rules, k)
      val (s, l) = (v "pf.s", v "pf.l")
      val differ = List.map (fn (a, b) => Not (Equal (value a, value b))) different
      val hyps = List.map (Set o v) variables @ [Set s, Set l] @ differ @ List.map (fn a => occ (value a, l)) premises @ [In (Ordered (s, l), c)]
      val known = List.map assume hyps
      val sets = List.take (known, List.length variables)
      val [s_set, l_set] = List.take (List.drop (known, List.length variables), 2)
      val values_pattern = Translator.tuple (List.map X variables)
      val (dt, vt) = (Translator.digits_term k, value values_pattern)
      val vals_set = set_of_value sets values_pattern
      val step = Ordered (dt, vt)
      val step_set = by [pair_set (dt, vt), digits_set k, vals_set] (Set step)
      val (longer_s, longer) = (Cons (step, s), Cons (value result, l))
      val s_new = by [code_set 6 [step, s], step_set, s_set] (Set longer_s)
      val r_set = set_of_value sets result
      val l_new = by [code_set 6 [value result, l], r_set, l_set] (Set longer)
      val whole = by [pair_set (longer_s, longer), s_new, l_new] (Set (Ordered (longer_s, longer)))
      val goal = In (Ordered (longer_s, longer), c)
      val raw = values (List.nth (#closed d, k + 1)) (List.map v variables @ [s, l])
      val raw = is (case statement raw of Implies (side, _) => chain [side, In (Ordered (s, l), c), Set (Ordered (longer_s, longer))] goal | _ => raise Fail "step_law") raw
      val th = by (raw :: whole :: known) goal
    in close (variables @ ["pf.s", "pf.l"]) (given hyps (join [s_new, l_new, th, cut [r_set, l_set] (values extends_cons [value result, l]),
         cut [r_set, l_set] (values first_occurs [value result, l])])) end
  val kept = ref ([] : (int * theorem) list)
  fun step_law k = case List.find (fn (j, _) => j = k) (!kept) of
      SOME (_, th) => th | NONE => let val th = step_law_of target cr target_rules k in kept := (k, th) :: !kept; th end

  type setting = {env : pattern, sets : theorem list, laws : law list, differ : theorem list, programs : prog list, move : (term * term) -> theorem -> theorem -> theorem}
  (* the law for the program t with the input actual, and the values of its variables *)
  fun law_for_input laws (t, actual) =
    case List.mapPartial (fn law as {vars, f, env, ...} : law => if f = t then Option.map (fn found => (law, found)) (match vars env actual []) else NONE) laws of
      (law, found) :: _ => (law, List.map (fn x => (case List.find (fn (y, _) => y = x) found of SOME (_, a) => (x, a) | NONE => raise Fail ("Writers: no value for " ^ x))) (#vars law))
    | [] => raise Fail "Writers: no law for a program"
  fun called laws command = case command of
      Call (Any t, pattern) => law_for_input laws (t, pattern)
    | Again (f, pattern) => law_for_input laws (v f, D (X f, pattern)) | _ => raise Fail "Writers: a call without a name"
  fun rule_values k ts = let val {variables, ...} : rule = List.nth (target_rules, k) in ListPair.zipEq (variables, ts) end
  fun needs_of laws command =
    case command of
      Step (k, ts) => List.map (Translator.put (rule_values k ts)) (#premises (List.nth (target_rules, k)))
    | _ => let val ({needs, ...}, found) = called laws command in List.map (put_known found) needs end
  (* as Translator.put, but a variable without a value stays *)
  and put_known found p = case p of
      X x => (case List.find (fn (y, _) => y = x) found of SOME (_, a) => a | NONE => p)
    | K _ => p | D (a, b) => D (put_known found a, put_known found b) | C (n, a) => C (n, put_known found a)

  fun run_on ({env, sets, programs, ...} : setting) (s, sets_here) prog unfold =
    run_program {known = sets_here @ sets @ digits_sets, unfold = unfold} programs prog (Pair_tree (env_tree env, Set_tree s))
  fun no_unfold _ _ _ = raise Fail "Writers: no program to unfold"
  fun is_set_of ({sets, ...} : setting) prog = prog_set (sets @ digits_sets @ numbers) prog

  (* one command: goal from its result. proof (s1, y1) [s1 is a set, y1 is a set, s1 is correct, the program gives s1, extends] new facts *)
  fun one_command (setting as {env, sets, laws, differ, ...} : setting) command (state as {s, y, s_set, y_set, correct = correct_here, extra, ...} : state) proof =
    let
      val prog = Translator.command_program env command
      val e = value env
    in case command of
         Step (k, ts) =>
           let
             val {variables, different, premises, result} = List.nth (target_rules, k)
             val found = rule_values k ts
             fun put a = Translator.put found a
             val th = values (step_law k) (List.map value ts @ [s, y])
             val differ_here = List.map (fn (a, b) => by differ (Not (Equal (value (put a), value (put b))))) different
             val th = cut (List.map (set_of_value sets) ts @ [s_set, y_set] @ differ_here @ List.map (has state o put) premises @ [correct_here]) th
             val (s1, y1) = (Cons (Ordered (Translator.digits_term k, value (Translator.tuple ts)), s), Cons (value (put result), y))
             val [a, b, c, d, new] = ListPair.mapEq (fn (p, th) => is p th)
               ([Set s1, Set y1, correct (s1, y1), extends (y, y1), occ (value (put result), y1)], split th 5)
             val (_, run) = run_on setting (s, [s_set]) prog no_unfold
             val run = is (gives (coded prog, Ordered (e, s), s1)) run
           in proof (s1, y1) [a, b, c, run, d] [(put result, new)] end
       | _ =>
           let
             val ({f, env = env', makes, extra = extra', law, ...}, found) = called laws command
             val th = values law (List.map (value o #2) found @ [s, y])
             val th = cut (List.map (set_of_value sets o #2) found @ [s_set, y_set, correct_here] @ List.map (has state) (needs_of laws command)) th
             (* what else the program needs: that some variables are different, or what is there already *)
             val th = List.foldl (fn (_, th) => case statement th of
                 Implies (p, _) => cut [case (List.find (fn h => statement h = p) extra, p) of (SOME h, _) => h | (_, Implies (Defined _, False)) => by differ p
                   | _ => raise Fail "Writers: what a program needs is not there"] th
               | _ => raise Fail "Writers") th (extra' y)
             val makes = List.map (put_known found) makes
             val all = (f, value (put_known found env'), s, y, List.map value makes)
           in open_result all (is (result_formula all) th) (fn (s1, y1) => fn a :: b :: c :: run' :: d :: new =>
                let val (_, run) = run_on setting (s, [s_set, a]) prog (fn _ => fn _ => fn _ => (Set_tree s1, run'))
                in proof (s1, y1) [a, b, c, is (gives (coded prog, Ordered (e, s), s1)) run, d] (ListPair.zipEq (makes, new)) end
              | _ => raise Fail "Writers") end end

  fun execute (setting as {env, sets, laws, move, ...} : setting) commands (state as {s, y, s_set, y_set, correct = correct_here, have, extra} : state) makes =
    let
      val e = value env
      val prog = Translator.writer env commands
      val all = (coded prog, e, s, y, List.map value makes)
    in case commands of
         [] =>
           let val (_, run) = run_on setting (s, [s_set]) prog no_unfold
           in has_result all (s, y) ([s_set, y_set, correct_here, is (gives (coded prog, Ordered (e, s), s)) run, values extends_itself [y]] @ List.map (has state) makes) end
       | command :: rest =>
           one_command setting command state (fn (s1, y1) => fn [a, b, c, run, ext] => (fn new =>
             let
               val later = List.concat (List.map (needs_of laws) rest) @ makes
               val old = List.filter (fn (p, _) => List.exists (fn q => p = q) later andalso not (List.exists (fn (q, _) => p = q) new)) have
               val old = List.map (fn (p, th) => (p, moved ext (value p) (set_of_value sets p) th)) old
               val state1 : state = {s = s1, y = y1, s_set = a, y_set = b, correct = c, have = new @ old, extra = List.map (move (y, y1) ext) extra}
             in case rest of
                  [] => has_result all (s1, y1) ([a, b, c, run, ext] @ List.map (has state1) makes)
                | _ =>
                    let
                      val first = Translator.command_program env command
                      val other = Translator.writer env rest
                      val all1 = (coded other, e, s1, y1, List.map value makes)
                    in open_result all1 (execute setting rest state1 makes) (fn (s2, y2) => fn a' :: b' :: c' :: run' :: ext' :: facts =>
                         let
                           val run2 = cut [is_set_of setting first, is_set_of setting other, set_of_value sets env, s_set, a, a', run, run']
                             (values then_law [coded first, coded other, e, s, s1, s2])
                           val ext2 = cut [ext, ext'] (values extends_twice [y, y1, y2])
                         in has_result all (s2, y2) (a' :: b' :: c' :: is (gives (coded prog, Ordered (e, s), s2)) run2 :: ext2 :: facts) end
                       | _ => raise Fail "Writers") end
             end) | _ => raise Fail "Writers") end

  (* the law of a list of commands. names: the variables for programs in env and in the commands. It assumes that they are sets *)
  fun law_of_commands (names, laws, differ, move) commands (spec as {vars, f, env, needs, extra, makes}) =
    let
      val hyps = law_hyps spec (sv, yv)
      val known = List.map assume hyps
      val n = List.length vars
      val [s_set, y_set, correct_here] = List.take (List.drop (known, n), 3)
      val facts = List.drop (known, n + 3)
      val setting = {env = env, sets = List.take (known, n) @ List.map (assume o Set o v) names, laws = laws, differ = differ,
                     programs = List.map (Any o v) names, move = move}
      val state = {s = sv, y = yv, s_set = s_set, y_set = y_set, correct = correct_here, have = ListPair.zip (needs, facts), extra = List.drop (facts, List.length needs)}
      val th = execute setting commands state makes
    in with_law spec (is (law_formula spec) (close (vars @ ["tr.s", "tr.y"]) (given hyps th))) end
  fun assumed_law spec = with_law spec (assume (law_formula spec))
  fun no_move _ _ _ = raise Fail "Writers: nothing to move"
end;
