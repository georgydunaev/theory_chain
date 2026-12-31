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

  fun distinct_patterns ps = List.foldl (fn (p, qs) => if List.exists (fn q => q = p) qs then qs else qs @ [p]) [] (ps : pattern list)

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
  (* f, g, e: what is known about the program "first f, then g", for the input (e, s) and each s *)
  val [step_a, step_b] = List.map v ["tr.a", "tr.b"]
  fun then_formula (both, f, g, e) =
    every ["tr.s", "tr.a", "tr.b"] (chain (List.map Set [sv, step_a, step_b] @ [gives (f, Ordered (e, sv), step_a), gives (g, Ordered (e, step_a), step_b)])
      (gives (both, Ordered (e, sv), step_b)))
  fun then_program (f, g) = Seq (Both (Fst, Any f), Any g)
  val then_law =
    let
      val [f, g, e] = List.map v ["tr.f", "tr.g", "tr.e"]
      val sets = List.map Set [f, g, e]
      val hyps = List.map Set [sv, step_a, step_b] @ [gives (f, Ordered (e, sv), step_a), gives (g, Ordered (e, step_a), step_b)]
      fun unfold _ t _ = if t = f then (Set_tree step_a, assume (List.nth (hyps, 3))) else (Set_tree step_b, assume (List.nth (hyps, 4)))
      val (_, th) = run_program {known = List.map assume (sets @ List.take (hyps, 3)), unfold = unfold} [] (then_program (f, g)) (Pair_tree (Set_tree e, Set_tree sv))
      val th = close ["tr.s", "tr.a", "tr.b"] (given hyps th)
    in close ["tr.f", "tr.g", "tr.e"] (given sets (is (then_formula (coded (then_program (f, g)), f, g, e)) th)) end
  type state = {s : term, y : term, s_set : theorem, y_set : theorem, correct : theorem, have : (pattern * theorem) list, extra : theorem list}
  fun has ({have, ...} : state) p =
    case List.find (fn (q, _) => p = q) have of SOME (_, th) => th | NONE => raise Fail "Writers: a fact is not there"
  (* digits_sets: the digits of the numbers of the rules, up to those of Stage03, are sets *)
  val digits_sets = List.tabulate (List.length R.stage03_rules, fn k =>
    let fun set t = case t of Number n => number_set n | Nothing => no_parts_set
              | Pair_tree (a, b) => by [pair_set (tree_term a, tree_term b), set a, set b] (Set (tree_term t)) | _ => raise Fail "digits"
        val t = digits_tree (digits Translator.width k)
    in is (Set (Translator.digits_term k)) (set t) end)
  (* the codes without parts are constants of the programs too, and are sets *)
  val digits_sets = digits_sets @ List.tabulate (12, fn n =>
    is (Set (value (C (n, K No_parts)))) (by [pair_set (number n, No_parts), number_set n, no_parts_set] (Set (Ordered (number n, No_parts)))))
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
      val all = close (variables @ ["pf.s", "pf.l"]) (given hyps (join [s_new, l_new, th, cut [r_set, l_set] (values extends_cons [value result, l]),
         cut [r_set, l_set] (values first_occurs [value result, l])]))
      (* [WHY] Terms are put in that have variables with the names of the rules. With other names for the bound variables, the kernel need not rename them *)
      val new = List.map (fn x => "pf.v." ^ x) variables
    in close (new @ ["pf.s", "pf.l"]) (values all (List.map v new @ [s, l])) end
  val kept = ref ([] : (int * theorem) list)
  fun step_law k = case List.find (fn (j, _) => j = k) (!kept) of
      SOME (_, th) => th | NONE => let val th = step_law_of target cr target_rules k in kept := (k, th) :: !kept; th end

  (* set: the values of patterns are sets *)
  type setting = {env : pattern, sets : theorem list, set : pattern -> theorem, laws : law list, differ : theorem list, programs : prog list}
  (* the law for the program t with the input actual, and the values of its variables *)
  fun law_for_input laws (t, actual) =
    case List.mapPartial (fn law as {vars, f, env, ...} : law => if f = t then Option.map (fn found => (law, found)) (match vars env actual []) else NONE) laws of
      (law, found) :: _ => (law, List.map (fn x => (case List.find (fn (y, _) => y = x) found of SOME (_, a) => (x, a) | NONE => raise Fail ("Writers: no value for " ^ x))) (#vars law))
    | [] => raise Fail "Writers: no law for a program"
  fun called laws command = case command of
      Call (Any t, pattern) => law_for_input laws (t, pattern)
    | Through (f, pattern) => law_for_input laws (v f, pattern) | Computed (_, f, pattern) => law_for_input laws (v f, pattern)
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

  (* one command: the theorem that it has a result, and the new facts *)
  fun one_command (setting as {env, sets, set, laws, differ, ...} : setting) command (state as {s, y, s_set, y_set, correct = correct_here, extra, ...} : state) =
    let
      val prog = Translator.command_program env command
      val e = value env
      fun result makes (s1, y1) ths =
        let val all = (coded prog, e, s, y, List.map value makes)
        in (makes, has_result all (s1, y1) (ListPair.mapEq (fn (p, th) => is p th) (parts_of_result all (s1, y1), ths))) end
    in case command of
         Step (k, ts) =>
           let
             val {variables, different, premises, result = new, ...} = List.nth (target_rules, k)
             val found = rule_values k ts
             fun put a = Translator.put found a
             val th = values (step_law k) (List.map value ts @ [s, y])
             val differ_here = List.map (fn (a, b) => by differ (Not (Equal (value (put a), value (put b))))) different
             val th = cut (List.map set ts @ [s_set, y_set] @ differ_here @ List.map (has state o put) premises @ [correct_here]) th
             val (s1, y1) = (Cons (Ordered (Translator.digits_term k, value (Translator.tuple ts)), s), Cons (value (put new), y))
             val (_, run) = run_on setting (s, [s_set]) prog no_unfold
           in case split th 5 of
                [a, b, c, d, there] => result [put new] (s1, y1) [a, b, c, run, d, there]
              | _ => raise Fail "Writers" end
       | _ =>
           let
             val ({f, env = env', makes, extra = extra', law, ...}, found) = called laws command
             val th = values law (List.map (value o #2) found @ [s, y])
             val th = cut (List.map (set o #2) found @ [s_set, y_set, correct_here] @ List.map (has state) (needs_of laws command)) th
             (* what else the program needs: that some variables are different, or what is there already *)
             val th = List.foldl (fn (_, th) => case statement th of
                 Implies (p, _) => cut [case (List.find (fn h => statement h = p) extra, p) of (SOME h, _) => h | (_, Implies (Defined _, False)) => by differ p
                   | _ => raise Fail "Writers: what a program needs is not there"] th
               | _ => raise Fail "Writers") th (extra' y)
             val makes = List.map (put_known found) makes
             val all = (f, value (put_known found env'), s, y, List.map value makes)
             val new = has_result (coded prog, e, s, y, List.map value makes)
           in (makes, open_result all (is (result_formula all) th) (fn (s1, y1) => fn a :: b :: c :: run' :: rest =>
                let
                  (* the computed values: what the programs for them give is known in extra *)
                  val computed = case command of Computed (values, _, _) => List.map (fn (x, g, p) => (v g, value (D (K (v g), p)), v x)) values | _ => []
                  fun unfold _ t x = case List.find (fn (g, e, _) => t = g andalso tree_term x = e) computed of
                      SOME (g, e, z) => (Set_tree z, case List.find (fn h => statement h = gives (g, e, z)) extra of
                        SOME h => h | NONE => raise Fail "Writers: a computed value is not known") | NONE => (Set_tree s1, run')
                  val (_, run) = run_on setting (s, [s_set, a]) prog unfold
                in new (s1, y1) (a :: b :: c :: is (gives (coded prog, Ordered (e, s), s1)) run :: rest) end
              | _ => raise Fail "Writers")) end end

  (* a program for its name x in th. proofs: for each assumption of th with this name, the assumption and its proof for the program *)
  fun put_program (x, program) proofs th =
    let
      val hyps = List.filter (free x) (assumptions th)
      fun proof_of h = case List.find (fn (p, _) => p = h) proofs of SOME (_, th) => th | NONE => raise Fail ("put_program: an assumption about " ^ x ^ " has no proof")
      val th = generalisation x (given hyps th)
    in cut (List.map proof_of hyps) (values th [program]) end

  (* The law of a list of commands. names: the variables for programs in env and in the commands. It assumes that they are sets.
     move (y, y1) ext h: what else is known about y, for a longer list y1.
     [WHY] The programs of the commands are large terms. So each command has its law, and these are put together with the variables tr.f.i for
     the program of the command i, tr.r.i for the program of all commands from i on, and tr.env for env. The programs are put in at the end *)
  fun law_of_commands (names, laws, differ, move) commands (spec as {vars, f, env, needs, extra, makes}) =
    let
      val hyps = law_hyps spec (sv, yv)
      val known = List.map assume hyps
      val count = List.length vars
      val sets = List.take (known, count) @ List.map (assume o Set o v) names
      val found = ref ([] : (pattern * theorem) list)      (* a pattern is used in many steps, so its theorem is kept *)
      fun set p =
        case p of
          X _ => set_of_value sets p | K _ => set_of_value sets p
        | _ => (case List.find (fn (q, _) => p = q) (!found) of
            SOME (_, th) => th
          | NONE =>
              let val th = case p of
                      D (a, b) => by [pair_set (value a, value b), set a, set b] (Set (value p))
                    | C (n, a) => by [pair_set (number n, value a), number_set n, set a] (Set (value p))
                    | _ => raise Fail "Writers"
              in found := (p, th) :: !found; th end)
      val setting = {env = env, sets = sets, set = set, laws = laws, differ = differ, programs = List.map (Any o v) names}
      val start : state = {s = sv, y = yv, s_set = List.nth (known, count), y_set = List.nth (known, count + 1), correct = List.nth (known, count + 2),
        have = ListPair.zip (needs, List.drop (known, count + 3)), extra = List.drop (known, count + 3 + List.length needs)}
      val e = value env
      val n = List.length commands
    in
      if n = 0 then
        let
          val prog = Translator.writer env commands
          val (_, run) = run_on setting (sv, [#s_set start]) prog no_unfold
          val th = has_result (coded prog, e, sv, yv, List.map value makes) (sv, yv)
            ([#s_set start, #y_set start, #correct start, is (gives (coded prog, Ordered (e, sv), sv)) run, values extends_itself [yv]] @ List.map (has start) makes)
        in with_law spec (is (law_formula spec) (close (vars @ ["tr.s", "tr.y"]) (given hyps th))) end
      else
        let
          fun f_name i = "tr.f." ^ Int.toString i
          fun r_name i = if i = n then f_name n else "tr.r." ^ Int.toString i
          val (fs, rs, here) = (v o f_name, v o r_name, v "tr.env")
          val all_needs = List.map (distinct_patterns o needs_of laws) commands
          (* for all s and y: what the command needs, and then its result. f, e: its program, or the variables *)
          fun command_hyps ps = [Set sv, Set yv, correct (sv, yv)] @ List.map (fn p => occ (value p, yv)) ps @ extra yv
          fun command_formula (f, e) (ps, new) = every ["tr.s", "tr.y"] (chain (command_hyps ps) (result_formula (f, e, sv, yv, List.map value new)))
          val command_laws = ListPair.mapEq (fn (command, ps) =>
            let
              val hyps = command_hyps ps
              val known = List.map assume hyps
              val state = {s = sv, y = yv, s_set = hd known, y_set = List.nth (known, 1), correct = List.nth (known, 2),
                have = ListPair.zip (ps, List.drop (known, 3)), extra = List.drop (known, 3 + List.length ps)}
              val (new, th) = one_command setting command state
              val prog = Translator.command_program env command
            in {prog = prog, needs = ps, new = new, law = is (command_formula (coded prog, e) (ps, new)) (close ["tr.s", "tr.y"] (given hyps th))} end) (commands, all_needs)
          fun later i = List.concat (List.drop (all_needs, i)) @ makes    (* the facts that are used after the command i *)
          (* runs: for the commands so far, the last first, the steps before and after with the theorems. ext: what occurs in yv occurs in y *)
          fun go i (state as {s, y, s_set, y_set, correct, have, extra} : state) ext runs =
            if i > n then
              let
                val ((_, _, last_run) :: earlier) = runs
                fun back (_, [], run) = run
                  | back (i, ((s0, s0_set), (s1, s1_set), run) :: rest, later) =
                      back (i - 1, rest, cut [s0_set, s1_set, s_set, run, later] (values (assume (then_formula (rs i, fs i, rs (i + 1), here))) [s0, s1, s]))
                val run = back (n - 1, earlier, last_run)
              in has_result (rs 1, here, sv, yv, List.map value makes) (s, y) ([s_set, y_set, correct, run, ext] @ List.map (has state) makes) end
            else
              let
                val {needs, new, ...} = List.nth (command_laws, i - 1)
                val th = values (assume (command_formula (fs i, here) (needs, new))) [s, y]
                val th = cut ([s_set, y_set, correct] @ List.map (has state) needs @ extra) th
                val all = (fs i, here, s, y, List.map value new)
              in open_result all (is (result_formula all) th) (fn (s1, y1) => fn a :: b :: c :: run :: ext1 :: facts =>
                   let
                     val facts = ListPair.zipEq (new, facts)
                     val later = later i
                     val old = List.filter (fn (p, _) => List.exists (fn q => p = q) later andalso not (List.exists (fn (q, _) => p = q) facts)) have
                     val old = List.map (fn (p, th) => (p, moved ext1 (value p) (set p) th)) old
                     val state1 = {s = s1, y = y1, s_set = a, y_set = b, correct = c, have = facts @ old, extra = List.map (move (y, y1) ext1) extra}
                     val ext = if i = 1 then ext1 else cut [ext, ext1] (values extends_twice [yv, y, y1])
                   in go (i + 1) state1 ext (((s, s_set), (s1, a), run) :: runs) end
                 | _ => raise Fail "Writers") end
          val th = go 1 start (#y_set start) []
          (* the programs for tr.r.i, then env, and the programs of the commands *)
          val env_set = assume (Set here)
          fun set_of_name x = (Set (v x), assume (Set (v x)))
          val th = List.foldl (fn (i, th) =>
              let
                val prog = then_program (fs i, rs (i + 1))
                val sets = [assume (Set (fs i)), assume (Set (rs (i + 1)))]
                val law = cut (sets @ [env_set]) (values then_law [fs i, rs (i + 1), here])
              in put_program (r_name i, coded prog) [(Set (rs i), prog_set (sets @ numbers) prog), (then_formula (rs i, fs i, rs (i + 1), here), law)] th end)
            th (List.tabulate (n - 1, fn i => i + 1))
          val th = put_program ("tr.env", e) (([(Set here, set env)]) @ List.tabulate (n, fn i =>
              let val {needs, new, ...} = List.nth (command_laws, i) in (command_formula (fs (i + 1), here) (needs, new), assume (command_formula (fs (i + 1), e) (needs, new))) end)) th
          (* [WHY] The last command first: its place is the deepest one. So at each place above it the kernel finds tr.f.i, before it has to
             look through the programs that are there already. In the other order the time is quadratic *)
          val th = List.foldl (fn (i, th) =>
              let
                val {prog, needs, new, law} = List.nth (command_laws, i - 1)
                val hyps = List.filter (free (f_name i)) (assumptions th)
                fun proof_of h = if h = Set (fs i) then is_set_of setting prog
                  else if h = command_formula (fs i, e) (needs, new) then law else raise Fail "Writers: an assumption about a command has no proof"
              in cut (List.map proof_of hyps) (all_elim (coded prog) (generalisation (f_name i) (given hyps th))) end)
            th (List.tabulate (n, fn i => n - i))
        in with_law spec (is (law_formula spec) (close (vars @ ["tr.s", "tr.y"]) (given hyps th))) end
    end
  fun assumed_law spec = with_law spec (assume (law_formula spec))
  fun no_move _ _ _ = raise Fail "Writers: nothing to move"
end;
