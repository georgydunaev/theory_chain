(* theory_chain/SetTheory/class_correct.ML: the result of the program in class_translator.ML is always correct, proved in Stage04.
   Load after step_translation.ML and class_translator.ML. Untrusted: each step is made by S. *)
functor ClassCorrect (structure Before : STAGE03 structure S : STAGE04 where type stage03 = Before.theorem
                      val definitions : Kernel.theorem list) =
struct

  structure Common = StepTranslation (structure Before = Before structure S = S val definitions = definitions
    val source_rules = StageRules.stage04_rules val target_rules = StageRules.stage03_rules
    val dropped = 21 val main_rule = 57
    val programs = ClassTranslator.names val basic_parts = ClassTranslator.basic_parts
    val step_named = ClassTranslator.step_named
    val translator = ClassTranslator.translator)
  open Terms S Common.W.K_.P.M.H.Tools.Rules Common.W.K_.P.M Names Common.W.K_.P.M.H CodeNames QuantifierNames ProgramNames ProofNames CheckerNames CorrectNames Common.W.K_.P Common.W.K_ Common.W Common
  structure T = ClassTranslator
  type class_part = T.class_part
  (* ==== the laws of the parts ====
     [WHY] The formulas in these proofs are large: "the element is r and the class is s" has more than a hundred parts, and each step for such a
     formula takes time. So each formula with parts gets a name: a variable c, with the equation (c = (n, parts)), where the parts are names too.
     Then all theorems about a command are small. The formulas are put in for their names at the end. For the same reason each program that
     finds or makes a value has a name, and also the library *)
  val library_names = T.library_names
  val lib_name = T.library_name
  val (lib, lib_pattern) = (v lib_name, X lib_name)
  val here = v "tr.env"                                    (* the input of a program that writes steps is (here, s) *)
  fun set_of_name x = assume (Set (v x))

  (* ---- names for formulas ---- *)
  type names = {suffix : string, found : (string * pattern) list ref}         (* the last one first. The parts of a formula come before it *)
  fun new_names suffix : names = {suffix = suffix, found = ref []}
  fun name_of ({suffix, found} : names) p =
    case List.find (fn (_, q) => p = q) (!found) of
      SOME (x, _) => X x
    | NONE => let val x = "c" ^ Int.toString (List.length (!found)) ^ suffix in found := (x, p) :: !found; X x end
  fun folded names p =
    case p of
      D (a, b) => if p = T.library then lib_pattern else D (folded names a, folded names b)
    | C (_, K _) => p | C (n, a) => name_of names (C (n, folded names a)) | _ => p
  fun folded_fact names p = case p of C (n, a) => C (n, folded names a) | _ => raise Fail "folded_fact"
  fun equation (x, p) = Equal (v x, value p)
  (* the value of a pattern with names is a set *)
  fun pattern_set p =
    case p of
      X x => set_of_name x | K (Variable x) => set_of_name x | K _ => no_parts_set
    | D (a, b) => by [pair_set (value a, value b), pattern_set a, pattern_set b] (Set (value p))
    | C (n, a) => by [pair_set (number n, value a), number_set n, pattern_set a] (Set (value p))
  (* two laws for equations, first for variables *)
  val [e1, e2, e3, e4] = List.map v ["ct.e1", "ct.e2", "ct.e3", "ct.e4"]
  val pairs_equal =
    let val hyps = [Equal (e1, e3), Equal (e2, e4)]
    in close ["ct.e1", "ct.e2", "ct.e3", "ct.e4"] (given hyps (is (Equal (Ordered (e1, e2), Ordered (e3, e4))) (Q.equal (List.map assume hyps) (Ordered (e1, e2), Ordered (e3, e4))))) end
  val equal_twice =
    let val hyps = [Equal (e1, e2), Equal (e2, e3)] in close ["ct.e1", "ct.e2", "ct.e3"] (given hyps (Q.transitive (assume (hd hyps)) (assume (List.last hyps)))) end
  (* p: a pattern with the names in equations. The pattern without them, and the theorem that their values are equal *)
  fun without_equations equations p =
    let
      val found = ref ([] : (string * (pattern * theorem)) list)
      fun both (a, b) =
        let val ((a', ea), (b', eb)) = (go a, go b)
        in if a = a' andalso b = b' then ((a, b), Q.reflexive (Ordered (value a, value b))) else ((a', b'), cut [ea, eb] (values pairs_equal [value a', value b', value a, value b])) end
      and go p =
        case p of
          X x => (case List.find (fn (y, _) => x = y) equations of
              NONE => (p, Q.reflexive (v x))
            | SOME (_, q) => (case List.find (fn (y, _) => x = y) (!found) of
                SOME (_, known) => known
              | NONE =>
                  let val (q', e) = go q
                      val e = is (Equal (value q', v x)) (cut [is (Equal (value q', value q)) e, turn (assume (equation (x, q)))] (values equal_twice [value q', value q, v x]))
                  in found := (x, (q', e)) :: !found; (q', e) end))
        | K _ => (p, Q.reflexive (value p))
        | D (a, b) => let val ((a, b), e) = both (a, b) in (D (a, b), e) end
        | C (n, a) => let val (a', e) = go a in (C (n, a'), if a = a' then Q.reflexive (value p) else cut [Q.reflexive (number n), e] (values pairs_equal [number n, value a', number n, value a])) end
    in go p end
  (* from make s: make t. e: (s = t) *)
  fun with_equal make (s, t) e th =
    let val hyps = [Equal (e1, e2), make e1]
        val law = close ["ct.e1", "ct.e2"] (given hyps (Q.replace [assume (hd hyps)] (assume (List.last hyps)) (make e2)))
    in is (make t) (cut [is (Equal (s, t)) e, is (make s) th] (values law [s, t])) end
  (* th: make of the value of p, a pattern with names. The same for the pattern without names; and back *)
  fun unfold_names equations make p th =
    let val (p', e) = without_equations equations p in if p = p' then th else with_equal make (value p, value p') (turn e) th end
  fun fold_names equations make p th =
    let val (p', e) = without_equations equations p in if p = p' then is (make (value p)) th else with_equal make (value p', value p) e th end

  (* ---- a law about a program, or about a rule, with names for all formulas.
     vars: the variables, and then the names of the equations. different: pairs that must be different. others: what else is assumed ---- *)
  type named_law = {vars : string list, f : term, env : pattern, needs : pattern list, equations : (string * pattern) list, different : (pattern * pattern) list,
    others : formula list, makes : pattern list, law : theorem}
  fun differ_formula (a, b) = Not (Equal (value a, value b))
  fun extra_hyps ({equations, different, others, ...} : named_law) = List.map equation equations @ List.map differ_formula different @ others
  fun named_hyps (law as {vars, needs, ...} : named_law) = List.map (Set o v) vars @ [Set sv, Set yv, correct (sv, yv)] @ List.map (fn p => occ (value p, yv)) needs @ extra_hyps law
  fun named_formula (law as {vars, f, env, makes, ...} : named_law) =
    every (vars @ ["tr.s", "tr.y"]) (chain (named_hyps law) (result_formula (f, value env, sv, yv, List.map value makes)))
  fun with_theorem ({vars, f, env, needs, equations, different, others, makes, ...} : named_law) th : named_law =
    {vars = vars, f = f, env = env, needs = needs, equations = equations, different = different, others = others, makes = makes, law = th}
  fun assumed_named law = with_theorem law (assume (named_formula law))
  fun for_program f ({vars, env, needs, equations, different, others, makes, law, ...} : named_law) : named_law =
    {vars = vars, f = f, env = env, needs = needs, equations = equations, different = different, others = others, makes = makes, law = law}
  val nothing_known = by [] (Not False)
  (* the names of the variables in a law that is used: no other variable has such a name. So nothing must be renamed when values are put in *)
  fun other_name x = if is_program x then x else x ^ "~"
  fun other p = case p of X x => X (other_name x) | K _ => p | D (a, b) => D (other a, other b) | C (n, a) => C (n, other a)
  (* the law with these names. others: what is assumed besides, for the new names *)
  fun in_other_names others ({vars, f, env, needs, equations, different, makes, law, ...} : named_law) : named_law =
    let
      val new : named_law = {vars = List.map other_name vars, f = f, env = other env, needs = List.map other needs, equations = List.map (fn (x, p) => (other_name x, other p)) equations,
        different = List.map (fn (a, b) => (other a, other b)) different, others = others, makes = List.map other makes, law = law}
    in new end
  fun moved_law old others =
    let val new = in_other_names others old
        val xs = #vars new @ ["tr.s", "tr.y"]
    in with_theorem new (is (named_formula new) (close xs (values (#law old) (List.map v xs)))) end

  (* from a law without names: the same with names for the formulas in needs and makes *)
  fun named_from (raw as {vars, f, env, needs, makes, extra, law, ...} : law) : named_law =
    let
      val names = new_names "~"
      val vars' = List.map other_name vars
      val fold = folded_fact names o other
      val (needs', makes') = (List.map fold needs, List.map fold makes)
      val equations = List.rev (!(#found names))
      val new : named_law = {vars = vars' @ List.map #1 equations, f = f, env = other env, needs = needs', equations = equations, different = [], others = [], makes = makes', law = law}
      val hyps = named_hyps new
      val known = List.map assume hyps
      val th = values law (List.map v vars' @ [sv, yv])
      val basics = List.map (assume o Set o v) vars' @ List.map assume [Set sv, Set yv, correct (sv, yv)]
      val premises = List.map (fn p => unfold_names equations (fn t => occ (t, yv)) p (assume (occ (value p, yv)))) needs'
      val th = cut (basics @ premises) th
      val raw_makes = List.map (value o other) makes
      val all = (f, value (other env), sv, yv, raw_makes)
      val th = open_result all (is (result_formula all) th) (fn (s1, y1) => fn a :: b :: c :: run :: ext :: made =>
          has_result (f, value (#env new), sv, yv, List.map value makes') (s1, y1) (a :: b :: c :: run :: ext ::
            ListPair.mapEq (fn (p, th) => fold_names equations (fn t => occ (t, y1)) p th) (makes', made))
        | _ => raise Fail "named_from")
    in with_theorem new (is (named_formula new) (close (#vars new @ ["tr.s", "tr.y"]) (given hyps th))) end

  (* ---- the rules of Stage03: for the steps s, which prove y, one more step by the rule k ---- *)
  type rule_law = {vars : string list, needs : pattern list, equations : (string * pattern) list, different : (pattern * pattern) list, result : pattern, law : theorem}
  fun one_more (k, vars) r =
    let val longer_s = Cons (Ordered (Tr.digits_term k, value (Tr.tuple (List.map X vars))), sv)
        val longer = Cons (r, yv)
    in conj [Set longer_s, Set longer, correct (longer_s, longer), extends (yv, longer), occ (r, longer)] end
  val rule_laws = ref ([] : (int * rule_law) list)
  fun rule_law k =
    case List.find (fn (j, _) => j = k) (!rule_laws) of
      SOME (_, law) => law
    | NONE =>
        let
          val {variables, different, premises, result} : rule = List.nth (StageRules.stage03_rules, k)
          val names = new_names "~"
          val fold = folded_fact names o other
          val (needs, result') = (List.map fold premises, fold result)
          val equations = List.rev (!(#found names))
          val vars = List.map other_name variables
          val differ = List.map (fn (a, b) => (other a, other b)) different
          val hyps = List.map (Set o v) (vars @ List.map #1 equations) @ [Set sv, Set yv, correct (sv, yv)] @ List.map (fn p => occ (value p, yv)) needs @
            List.map equation equations @ List.map differ_formula differ
          val raw = values (step_law k) (List.map v vars @ [sv, yv])
          val raw = cut (List.map set_of_name vars @ List.map (assume o Set) [sv, yv] @ List.map (assume o differ_formula) differ @
            List.map (fn p => unfold_names equations (fn t => occ (t, yv)) p (assume (occ (value p, yv)))) needs @ [assume (correct (sv, yv))]) raw
          val th = fold_names equations (one_more (k, vars)) result' raw
          val all = vars @ List.map #1 equations
          val law = {vars = all, needs = needs, equations = equations, different = differ, result = result', law = close (all @ ["tr.s", "tr.y"]) (given hyps th)}
        in rule_laws := (k, law) :: !rule_laws; law end
  (* ---- the library, as a variable: for each name in it, a program that finds the library, and then goes the way to the name, finds the
     program with this name. This needs that lib is the library ---- *)
  val (qv, inv) = (v "ct.q", v "ct.in")
  fun steps_of Fst = [] | steps_of (Seq (way, step)) = steps_of way @ [step] | steps_of _ = raise Fail "steps_of"
  fun go_on way steps = List.foldl (fn (step, way) => Seq (way, step)) way steps
  val library_ways = List.map (fn f => (f, steps_of (valOf (Tr.place_of T.library (X f))))) library_names
  fun finds_formula (f, steps) = every ["ct.q", "ct.in"] (chain [Set qv, Set inv, gives (qv, inv, lib)] (gives (coded (go_on (Any qv) steps), inv, v f)))
  val is_library = Equal (lib, value T.library)
  val finds_laws = List.map (fn (f, steps) =>
    let
      val hyps = [Set qv, Set inv, gives (qv, inv, lib)]
      val run = Q.replace [assume is_library] (assume (List.last hyps)) (gives (qv, inv, value T.library))
      val (_, th) = run_program {known = List.map set_of_name library_names @ List.map assume hyps, unfold = fn _ => fn _ => fn _ => (env_tree T.library, run)}
        (List.map (Any o v) library_names) (go_on (Any qv) steps) (Set_tree inv)
    in (f, is (finds_formula (f, steps)) (close ["ct.q", "ct.in"] (given hyps th))) end) library_ways

  (* ---- the programs that find or make a value from the input: each one has a name g, and it is known what it gives.
     code: with names for the programs that make parts of the value ---- *)
  type maker = {pattern : pattern, name : string, code : prog, result : tree, lemma : theorem, way : bool}
  type making = {env : pattern, names : names, makers : maker list ref, set : pattern -> theorem}      (* env: without names *)
  fun gives_formula (g, e) result = every ["tr.s"] (Implies (Set sv, gives (g, Ordered (e, sv), tree_term result)))
  fun known_sets ({names, makers, env, ...} : making) =
    assume (Set here) :: assume (Set sv) :: List.map (set_of_name o #1) (!(#found names)) @ List.map (set_of_name o #name) (!makers) @
    List.map set_of_name (List.filter (not o is_program) (distinct (variables_in env))) @ digits_sets
  (* what the names of programs in a program give for the input (here, s) *)
  fun by_name ({makers, ...} : making) s_set t =
    case List.find (fn {name, ...} : maker => v name = t) (!makers) of
      SOME {name, result, ...} => SOME (result, cut [s_set] (values (assume (gives_formula (t, here) result)) [case statement s_set of
        p => (case p of Implies (Forall (_, Implies (In (s, _), _)), _) => s | _ => raise Fail "by_name")]))
    | NONE => NONE
  (* the way to a value in env. The input is (env, s), with names for the formulas in env *)
  fun way_result ({env, names, ...} : making) way =
    let
      val e = folded names env
      val x = Ordered (value e, sv)
      val sets = [is (Set x) (by [pair_set (value e, sv), pattern_set e, assume (Set sv)] (Set x)), assume (Set sv)]
      val known = sets @ List.map set_of_name (variables_in e @ List.map #1 (!(#found names)))
      val programs = List.map (Any o v) (List.filter is_program (variables_in e))
      val library_way = Tr.place_of env T.library
      fun run prog input unfold = run_program {known = known, unfold = fn _ => fn _ => fn _ => unfold ()} programs prog input
      fun go way =
        case way of
          Fst => run Fst (Pair_tree (env_tree e, Set_tree sv)) (fn _ => raise Fail "way_result")
        | Seq (first, step) =>
            let
              val (t, th) = go first
              val (t, th) = case t of
                  Set_tree (Variable x) => (case List.find (fn (y, _) => x = y) (!(#found names)) of
                      SOME (_, p) => (env_tree p, Q.replace [assume (equation (x, p))] th (gives (coded first, Ordered (value e, sv), value p)))
                    | NONE => raise Fail "way_result: no parts")
                | _ => (t, th)
              val known = prog_set [] first :: known
            in run_program {known = known, unfold = fn _ => fn _ => fn _ => (t, th)} programs (Seq (Any (coded first), step)) (Set_tree x) end
        | _ => raise Fail "way_result"
      fun to_library (way, steps) =                        (* the way goes through the library, and then these steps *)
        if SOME way = library_way then SOME (way, steps) else case way of Seq (way, step) => to_library (way, step :: steps) | _ => NONE
    in case to_library (way, []) of
         SOME (first, steps as _ :: _) =>
           let val (f, _) = valOf (List.find (fn (_, s) => s = steps) library_ways)
               val (_, th) = go first
           in (Program (Any (v f)), cut [prog_set [] first, hd sets, is (gives (coded first, x, lib)) th] (values (assume (finds_formula (f, steps))) [coded first, x])) end
       | _ => go way end
  (* the program that makes the value of p. For a formula with parts it gets a name *)
  fun filled (making as {env, names, makers, ...} : making) p =
    case p of
      K t => Const t
    | C (_, K _) => Const (value p)
    | _ =>
      let
        fun new code way prove =
          let
            val g = "g" ^ Int.toString (List.length (!makers))
            val (result, th) = prove ()
            val lemma = discharge (Set sv) th
            val lemma = generalisation "tr.s" lemma
          in makers := {pattern = p, name = g, code = code, result = result, lemma = lemma, way = way} :: !makers; Any (v g) end
      in case List.find (fn {pattern, ...} : maker => p = pattern) (!makers) of
           SOME {name, ...} => Any (v name)
         | NONE => (case Tr.place_of env p of
             SOME way => new way true (fn _ => way_result making way)
           | NONE => (case p of
               D (a, b) => Both (filled making a, filled making b)
             | C (n, a) =>
                 let
                   val code = Both (Const (number n), filled making a)
                   val c = folded names p
                   val x = case c of X x => x | _ => raise Fail "filled"
                 in new code false (fn _ =>
                      let val (_, th) = run_program {known = known_sets making, unfold = fn _ => fn t => fn _ => valOf (by_name making (assume (Set sv)) t)} [] code (Pair_tree (Set_tree here, Set_tree sv))
                          val (_, q) = valOf (List.find (fn (y, _) => x = y) (!(#found names)))
                      in (env_tree c, Q.replace [turn (assume (equation (x, q)))] th (gives (coded code, Ordered (here, sv), v x))) end) end
             | _ => raise Fail "filled: no value")) end

  (* ---- one command: a law for the variable here ---- *)
  type command_law = {prog : prog, needs : pattern list, new : pattern list, law : theorem}
  fun command_hyps needs = [Set sv, Set yv, correct (sv, yv)] @ List.map (fn p => occ (value p, yv)) needs
  fun command_formula f (needs, new) = every ["tr.s", "tr.y"] (chain (command_hyps needs) (result_formula (f, here, sv, yv, List.map value new)))
  (* the values for the variables of a law: first those in found, then those of the equations *)
  fun with_equations names equations found =
    List.foldl (fn ((x, q), found) => if List.exists (fn (y, _) => x = y) found then found else found @ [(x, name_of names (put_known found q))]) found equations
  fun value_in found x = case List.find (fn (y, _) => x = y) found of SOME (_, p) => p | NONE => raise Fail ("no value for " ^ x)
  fun one_command_law (making as {names, ...} : making) (laws : named_law list) differ command : command_law =
    let
      val basics = List.map assume [Set sv, Set yv, correct (sv, yv)]
      fun finish (prog, needs, new) th = {prog = prog, needs = needs, new = new, law = is (command_formula (coded prog) (needs, new)) (close ["tr.s", "tr.y"] (given (command_hyps needs) th))}
      fun run prog more unfold =
        #2 (run_program {known = more @ known_sets making, unfold = fn _ => fn t => fn x => case by_name making (assume (Set sv)) t of SOME a => a | NONE => unfold t} [] prog (Pair_tree (Set_tree here, Set_tree sv)))
      (* the law, for these values *)
      fun use_law (law, vars, needs, equations, different, others) found =
        let
          val th = values law (List.map (value o value_in found) vars @ [sv, yv])
          val equal = List.map (fn (x, q) => assume (Equal (value (value_in found x), value (put_known found q)))) equations
          val differ = List.map (fn (a, b) => differ (put_known found a, put_known found b)) different
        in cut (List.map (pattern_set o value_in found) vars @ basics @ List.map (fn p => assume (occ (value p, yv))) needs @ equal @ differ @ others) th end
    in
      case command of
        Tr.Step (k, ts) =>
          let
            val {vars, needs, equations, different, result, law} = rule_law k
            val ts' = List.map (folded names) ts
            val found = with_equations names equations (ListPair.zipEq (List.take (vars, List.length ts), ts'))
            val (needs, new) = (List.map (put_known found) needs, put_known found result)
            val prog = Both (Const (number 6), Both (Both (Const (Tr.digits_term k), filled making (Tr.tuple ts)), Snd))
            val th = use_law (law, vars, needs, equations, different, []) found
            val (s1, y1) = (Cons (Ordered (Tr.digits_term k, value (Tr.tuple ts')), sv), Cons (value new, yv))
            val run = run prog [] (fn _ => raise Fail "one_command_law")
          in case split th 5 of
               [a, b, c, d, there] => finish (prog, needs, [new]) (has_result (coded prog, here, sv, yv, [value new]) (s1, y1)
                 [is (Set s1) a, is (Set y1) b, is (correct (s1, y1)) c, is (gives (coded prog, Ordered (here, sv), s1)) run, is (extends (yv, y1)) d, is (occ (value new, y1)) there])
             | _ => raise Fail "one_command_law" end
      | _ =>
          let
            val (f, a) = case command of Tr.Through (f, a) => (v f, a) | Tr.Call (Any t, a) => (t, a) | _ => raise Fail "one_command_law"
            val a' = folded names a
            val ({vars, needs, equations, different, others, makes, env, law, ...}, found) =
              case List.mapPartial (fn law : named_law => if #f law = f then Option.map (fn found => (law, found)) (match (#vars law) (#env law) a' []) else NONE) laws of
                one :: _ => one | [] => raise Fail "one_command_law: no law"
            val found = with_equations names equations found
            val (needs, new) = (List.map (put_known found) needs, List.map (put_known found) makes)
            val th = use_law (law, vars, needs, equations, different, List.map (fn p => assume (substitute_all found p)) others) found
            val input = value (put_known found env)
            val prog = case command of
                Tr.Through (f, a) => Seq (Both (filled making (X f), Both (filled making a, Snd)), Go) | _ => Seq (Both (filled making a, Snd), Any f)
            val all = (f, input, sv, yv, List.map value new)
          in finish (prog, needs, new) (open_result all (is (result_formula all) th) (fn (s1, y1) => fn a :: b :: c :: run' :: rest =>
               let
                 val run = run prog (a :: assume (Set f) :: List.map set_of_name (List.filter is_program (distinct (variables_in a')))) (fn t => if t = f then (Set_tree s1, run') else raise Fail "one_command_law: a program")
               in has_result (coded prog, here, sv, yv, List.map value new) (s1, y1) (a :: b :: c :: is (gives (coded prog, Ordered (here, sv), s1)) run :: rest) end
             | _ => raise Fail "one_command_law")) end
    end
  (* others: about the variables with other names *)
  and substitute_all found p = List.foldl (fn ((x, a), p) => if is_program x then p else substitute (value a, x, p)) p found

  (* ---- the law of a list of commands, from those of the commands, for the program f. As law_of_commands in writers.ML, but with names ---- *)
  fun differ_by ({found, ...} : names) assumed (a, b) =
    case (List.exists (fn p => p = (a, b)) assumed, List.exists (fn p => p = (b, a)) assumed) of
      (true, _) => assume (differ_formula (a, b))
    | (_, true) => discharge (Equal (value a, value b)) (by [assume (differ_formula (b, a)), turn (assume (Equal (value a, value b)))] False)
    | _ =>
      let
        fun code p = case p of
            C (n, a) => (n, a, [])
          | X x => (case List.find (fn (y, _) => x = y) (!found) of SOME (_, C (n, a)) => (n, a, [turn (assume (equation (x, C (n, a))))]) | _ => raise Fail ("not known to be different: " ^ x))
          | _ => raise Fail "not known to be different"
        val ((m, a', one), (n, b', two)) = (code a, code b)
        val _ = if m = n then raise Fail "not known to be different: the same kind" else ()
        val th = not_equal (m, value a') (n, value b') [pattern_set a', pattern_set b']
      in if List.null one andalso List.null two then is (differ_formula (a, b)) th else Q.replace (one @ two) th (differ_formula (a, b)) end
  (* the names of programs in a program *)
  fun called_names prog =
    case prog of
      Any (Variable x) => [x] | Both (a, b) => called_names a @ called_names b | Seq (a, b) => called_names a @ called_names b
    | If (a, b, c, d) => List.concat (List.map called_names [a, b, c, d]) | _ => []
  (* a law for each input of the form (e, s) *)
  type closed_law = {prog : prog, needs : pattern list, new : pattern list, law : theorem}
  fun formula_for e f (needs, new) = every ["tr.s", "tr.y"] (chain (command_hyps needs) (result_formula (f, e, sv, yv, List.map value new)))
  fun set_of_code prog = prog_set (List.map set_of_name (called_names prog) @ digits_sets @ numbers) prog
  (* a few commands, one after the other: the law that they prove makes *)
  fun few_commands (e, e_set) (laws : closed_law list) makes : closed_law =
    let
      val n = List.length laws
      fun f_name i = "tr.f." ^ Int.toString i
      fun r_name i = if i = n then f_name n else "tr.r." ^ Int.toString i
      val (fs, rs) = (v o f_name, v o r_name)
      val [s_set, y_set, right] = List.map assume [Set sv, Set yv, correct (sv, yv)]
      (* what must be there before, and what is used after the command i *)
      val (_, needs) = List.foldl (fn ({needs, new, ...}, (there, found)) =>
        (new @ there, found @ List.filter (fn p => not (List.exists (fn q => p = q) (there @ found))) (distinct_patterns needs))) ([], []) laws
      val all_new = List.concat (List.map #new laws)
      val needs = needs @ List.filter (fn p => not (List.exists (fn q => p = q) (all_new @ needs))) (distinct_patterns makes)
      fun later i = List.concat (List.map #needs (List.drop (laws, i))) @ makes
      fun there have p = case List.find (fn (q, _) => p = q) have of SOME (_, th) => th | NONE => raise Fail "few_commands: a fact is not there"
      val whole = List.map value makes
      fun go i (s, y, s_set, y_set, correct, have) ext runs =
        if i > n then
          let
            val ((_, _, last_run) :: earlier) = runs
            fun back (_, [], run) = run
              | back (i, ((s0, s0_set), (s1, s1_set), run) :: rest, later) =
                  back (i - 1, rest, cut [s0_set, s1_set, s_set, run, later] (values (assume (then_formula (rs i, fs i, rs (i + 1), here))) [s0, s1, s]))
          in has_result (rs 1, here, sv, yv, whole) (s, y) ([s_set, y_set, correct, back (n - 1, earlier, last_run), ext] @ List.map (there have) makes) end
        else
          let
            val {needs, new, ...} = List.nth (laws, i - 1)
            val th = values (assume (command_formula (fs i) (needs, new))) [s, y]
            val th = cut ([s_set, y_set, correct] @ List.map (there have) needs) th
            val all = (fs i, here, s, y, List.map value new)
          in open_result all (is (result_formula all) th) (fn (s1, y1) => fn a :: b :: c :: run :: ext1 :: facts =>
               let
                 val facts = ListPair.zipEq (new, facts)
                 val later = later i
                 val old = List.filter (fn (p, _) => List.exists (fn q => p = q) later andalso not (List.exists (fn (q, _) => p = q) facts)) have
                 val old = List.map (fn (p, th) => (p, moved ext1 (value p) (pattern_set p) th)) old
                 val ext = if i = 1 then ext1 else cut [ext, ext1] (values extends_twice [yv, y, y1])
               in go (i + 1) (s1, y1, a, b, c, facts @ old) ext (((s, s_set), (s1, a), run) :: runs) end
             | _ => raise Fail "few_commands") end
      val th = go 1 (sv, yv, s_set, y_set, right, List.map (fn p => (p, assume (occ (value p, yv)))) needs) y_set []
      val here_set = assume (Set here)
      val th = List.foldl (fn (i, th) =>
          let
            val prog = then_program (fs i, rs (i + 1))
            val sets = [assume (Set (fs i)), assume (Set (rs (i + 1)))]
            val law = cut (sets @ [here_set]) (values then_law [fs i, rs (i + 1), here])
          in put_program (r_name i, coded prog) [(Set (rs i), prog_set (sets @ numbers) prog), (then_formula (rs i, fs i, rs (i + 1), here), law)] th end)
        th (List.tabulate (n - 1, fn i => i + 1))
      val th = put_program ("tr.env", e) ((Set here, e_set) ::
        ListPair.mapEq (fn (i, {needs, new, ...}) => (command_formula (fs i) (needs, new), assume (formula_for e (fs i) (needs, new)))) (List.tabulate (n, fn i => i + 1), laws)) th
      val th = List.foldl (fn (i, th) =>
          let val {prog, needs, new, law} = List.nth (laws, i - 1)
          in put_program (f_name i, coded prog) [(Set (fs i), set_of_code prog), (formula_for e (fs i) (needs, new), law)] th end)
        th (List.tabulate (n, fn i => i + 1))
      fun one_after_the_other [p] = p | one_after_the_other (p :: ps) = Seq (Both (Fst, p), one_after_the_other ps) | one_after_the_other [] = raise Fail "few_commands"
      val prog = one_after_the_other (List.map #prog laws)
    in {prog = prog, needs = needs, new = makes, law = is (formula_for e (coded prog) (needs, makes)) (close ["tr.s", "tr.y"] (given (command_hyps needs) th))} end
  fun compose (making as {env, names, makers, ...} : making) (command_laws : command_law list) (law : named_law) =
    let
      val {vars, needs, makes, equations, ...} = law
      val e = folded names env
      val e_set = pattern_set e
      val e = value e
      (* th is about here and about the makers that prog calls: the same about e, with their programs. closed: those of the makers *)
      fun closed_makers closed prog th =
        let
          val used = List.filter (fn (name, _, _, _) => List.exists (fn x => x = name) (called_names prog)) closed
          val th = put_program ("tr.env", e) ((Set here, e_set) ::
            List.map (fn (name, _, result, _) => (gives_formula (v name, here) result, assume (gives_formula (v name, e) result))) used) th
        in List.foldl (fn ((name, (full, full_set), result, lemma), th) =>
             put_program (name, coded full) [(Set (v name), full_set), (gives_formula (v name, e) result, lemma)] th) th used end
      fun full_code closed prog = Tr.named (List.map (fn (name, (full, _), _, _) => (name, full)) closed) prog
      val closed = List.foldl (fn ({name, code, lemma, result, way, ...} : maker, closed) =>
          let
            val full = full_code closed code
            val lemma = if way then lemma else closed_makers closed code lemma
          in (name, (full, set_of_code full), result, is (gives_formula (coded full, e) result) lemma) :: closed end) [] (List.rev (!makers))
      val closed_laws = List.map (fn {prog, needs, new, law} : command_law =>
        let val full = full_code closed prog
        in {prog = full, needs = needs, new = new, law = is (formula_for e (coded full) (needs, new)) (closed_makers closed prog law)} end) command_laws
      (* [WHY] In a long list, each command would be put into a large theorem. So the last few get one law, and this is the last command of those
         before them *)
      fun all laws =
        let val n = List.length laws
        in if n <= 8 then few_commands (e, e_set) laws makes
           else few_commands (e, e_set) (List.take (laws, 7) @ [all (List.drop (laws, 7))]) makes end
      val hyps = named_hyps law
      val basics = List.map assume [Set sv, Set yv, correct (sv, yv)]
      val start = List.map (fn p => (p, assume (occ (value p, yv)))) needs
      fun there p = case List.find (fn (q, _) => p = q) start of SOME (_, th) => th | NONE => raise Fail "compose: a fact is not there"
      val th = if List.null closed_laws then
          let val (_, run) = run_program {known = [e_set, hd basics], unfold = no_unfold} [] Snd (Pair_tree (Set_tree e, Set_tree sv))
          in has_result (Second, e, sv, yv, List.map value makes) (sv, yv) (basics @ [run, values extends_itself [yv]] @ List.map there makes) end
        else let val {needs, law, ...} = all closed_laws in cut (basics @ List.map there needs) (values law [sv, yv]) end
      (* the formulas for the names that are not in the law *)
      val inner = List.take (!(#found names), List.length (!(#found names)) - List.length equations)
      val th = List.foldl (fn ((x, p), th) =>
          put_program (x, value p) [(Set (v x), pattern_set p), (equation (x, p), Q.reflexive (value p))] th) th inner
    in with_theorem law (is (named_formula law) (close (vars @ ["tr.s", "tr.y"]) (given hyps th))) end

  (* ---- the laws of the parts of the class translator ---- *)
  val used_laws = List.map (fn (p : part) => named_from (assumed_law (part_spec (v (#name p)) p))) (T.itself_part :: T.basic_parts)
  val q0 = X "q0"
  fun uses_q0 commands = List.exists (fn c => case c of Tr.Through (_, D (_, D (a, b))) => a = q0 andalso b = q0 | _ => false) commands
  val itself_q0 : named_law =
    let val {vars, f, env, needs, makes, ...} = works_spec q0
        val law : named_law = {vars = vars, f = f, env = env, needs = needs, equations = [], different = [], others = [], makes = makes, law = nothing_known}
    in with_theorem law (is (named_formula law) (assume (works q0))) end
  (* the law of a part or a layer, for the program f, without its proof. renamed: with the names for a law that is used *)
  fun class_law f {part = {env, needs, makes, ...} : part, different, q0_works} names : named_law =
    let
      val env = folded names env
      val (needs, makes) = (List.map (folded_fact names) needs, List.map (folded_fact names) makes)
      val different = List.map (fn (a, b) => (folded names a, folded names b)) different
      val equations = List.rev (!(#found names))
      val vars = List.filter (fn x => not (is_program x) andalso not (List.exists (fn (y, _) => x = y) equations)) (distinct (variables_in env @ List.concat (List.map variables_in (needs @ makes))))
    in {vars = vars @ List.map #1 equations, f = f, env = env, needs = needs, equations = equations, different = different,
        others = if q0_works then [works q0] else [], makes = makes, law = nothing_known} end
  fun as_used q0_works law = assumed_named (in_other_names (if q0_works then [works (other q0)] else []) law)
  (* the laws of all parts, as the other parts use them. [WHY] Each is made once, so the same large formula is not in memory many times *)
  val laws_as_used = List.map (fn {part, different, layers, ...} : class_part =>
    let val q0_works = uses_q0 (#commands (hd layers))
    in (#name part, as_used q0_works (class_law (v (#name part)) {part = part, different = different, q0_works = q0_works} (new_names ""))) end) T.class_parts
  fun class_laws ({layers, different, ...} : class_part) =
    let
      val q0_works = uses_q0 (#commands (hd layers))
      fun spec f layer = class_law f {part = layer, different = different, q0_works = q0_works}
      fun one (n, layer as {name, env, commands, ...} : part) =
        let
          val names = new_names ""
          val law = spec (coded_part layer) layer names
          fun used (f, _) = List.mapPartial (fn (x, law) => if x = f then SOME law else NONE) laws_as_used
          val laws = if n = 0 then (if q0_works then [itself_q0] else []) @ used_laws @ List.concat (List.map (fn c => case c of Tr.Through a => used a | _ => []) commands)
            else let val before_it = List.nth (layers, n - 1) in [as_used q0_works (spec (v (#name before_it)) before_it (new_names ""))] end
          val making : making = {env = env, names = names, makers = ref [], set = pattern_set}
          val command_laws = List.map (one_command_law making laws (differ_by names (#different law))) commands
        in (name, compose making command_laws law) end
    in ListPair.map one (List.tabulate (List.length layers, fn n => n), layers) end
  (* for each part: its layers with their laws. The last one is the part itself *)
  val laws_of_parts = List.map (fn p : class_part => (p, class_laws p)) T.class_parts

  (* ==== the translation of a formula or a term ==== *)
  val (tr, ls) = (v T.tr_name, v T.list_name)
  val does_tr = does (coded T.translation_program, tr)
  val does_ls = does (coded T.list_program, ls)
  val [n0, n1, n2, n3] = [T.n0, T.n1, T.n2, T.n3]
  val (letter, bottom, to, all) = (T.letter, Tr.bottom, Tr.to, Tr.all)
  fun member_of (a, b) = C (3, D (a, b)) fun class_of (i, p) = C (7, D (i, p)) fun cons (p, l) = C (6, D (p, l))
  val nil_pattern = C (5, K No_parts)
  fun translation_input (j, n, x) = D (X T.tr_name, D (j, D (n, x)))
  fun list_input l = D (X T.list_name, l)
  (* a result that is known: (input, result, the theorem) *)
  type known_result = term * tree * theorem
  fun result_of (f, input, z) th : known_result = (value input, env_tree z, is (gives (f, value input, value z)) th)
  (* run the two programs. results: what is known. All other runs are made here *)
  fun translate known (results : known_result list) (f, input) =
    let
      val known = known @ List.map (assume o Set) [tr, ls] @ no_parts_set :: List.tabulate (12, number_set) @ digits_sets
      fun go f x =
        case List.find (fn (y, _, _) => tree_term x = y) results of
          SOME (_, z, th) => (z, th)
        | NONE =>
            let val (prog, does) = if f = tr then (T.translation_program, does_tr) else if f = ls then (T.list_program, does_ls) else raise Fail "translate"
                val (y, th) = run_program {known = known, unfold = fn _ => fn t => fn x => go t x} [Any tr, Any ls] prog x
            in (y, cut [th] (values (assume does) [tree_term x, tree_term y])) end
    in go f (env_tree input) end
  fun translated known results input z = is (gives (tr, value (translation_input input), value z)) (#2 (translate known results (tr, translation_input input)))
  fun letter_is_not_new x = is (differ_formula (letter x, n0)) (not_equal (1, v x) (8, No_parts) [set_of_name x, no_parts_set])

  (* ---- the expressions: the least class with these. An expression is a formula or a term ---- *)
  val ex = v "ct.ex"
  val expression_clauses : Clauses.clause list =
    let fun clause variables premises result = {variables = variables, side = conj (Not False :: List.map (Set o v) variables), premises = List.map v premises, result = value result}
        val [p, q, a, b, i] = [X "p", X "q", X "a", X "b", letter "i"]
    in [clause [] [] bottom, clause ["i"] [] i, clause ["p", "q"] ["p", "q"] (to (p, q)), clause ["a", "b"] ["a", "b"] (member_of (a, b)),
        clause ["i", "p"] ["p"] (all (i, p)), clause ["i", "p"] ["p"] (class_of (i, p))] end
  val expressions = I.assumed ex expression_clauses
  fun is_expression t = In (t, ex)
  (* p is an expression, if its variables are *)
  fun expression_of known p =
    let
      fun closed n xs parts =
        by (values (List.nth (#closed expressions, n)) (List.map value xs) :: List.map (expression_of known) parts @ List.map (is_set_of known) xs @ [is_set_of known p] @ known) (is_expression (value p))
    in case p of
         X x => by known (is_expression (v x)) | C (0, _) => closed 0 [] []
       | C (1, i) => closed 1 [i] [] | C (2, D (p, q)) => closed 2 [p, q] [p, q] | C (3, D (a, b)) => closed 3 [a, b] [a, b]
       | C (4, D (C (1, i), p)) => closed 4 [i, p] [p] | C (7, D (C (1, i), p)) => closed 5 [i, p] [p] | _ => raise Fail "expression_of" end
  and is_set_of known p = set_of_value known p
  (* ---- each expression x has a translation for each j and n, and the program for formulas works for it ---- *)
  fun there_is input z = conj [Set z, gives (tr, value (translation_input input), z), works_term z]
  fun has_result_for input = Exists ("ct.z", there_is input (v "ct.z"))
  fun all_results x = every ["ct.j", "ct.n"] (chain [Set (v "ct.j"), Set (v "ct.n")] (has_result_for (X "ct.j", X "ct.n", x)))
  (* works for a pattern, from works for its variables *)
  fun works_for sets known p =
    let fun one law ts parts = is (works p) (cut (List.map (set_of_value sets) ts @ List.map (works_for sets known) parts) (values law (List.map value ts)))
    in case p of
         X _ => by known (works p) | C (0, _) => is (works p) works_bottom | C (3, D (a, b)) => one works_member [a, b] []
       | C (2, D (a, b)) => one works_to [a, b] [a, b] | C (4, D (i, a)) => one works_all [i, a] [a] | _ => raise Fail "works_for" end
  (* from (all_results x), for an input: proof (z is a set) (the result) (the program works for z) *)
  fun open_result_for z known (input as (j, n, x)) th proof =
    take z (is (has_result_for input) (cut [set_of_value known j, set_of_value known n] (values th [value j, value n]))) (fn h =>
      let val [a, b, c] = split h 3 in proof (is (Set (v z)) a) (is (gives (tr, value (translation_input input), v z)) b) (is (works (X z)) c) end)
  val expressions_translated =
    let
      val property = ("ct.x", all_results (X "ct.x"))
      val [j, n, z1, z2] = List.map X ["ct.j", "ct.n", "z1", "z2"]
      val jn = [Set (v "ct.j"), Set (v "ct.n")]
      fun split_all h = case statement h of
          Implies (Implies (_, Implies (_, False)), False) => split_all (and_left h) @ split_all (and_right h) | _ => [h]
      fun step k known =
        let
          val known = List.map assume jn @ List.concat (List.map split_all known)
          val [i, p, q, a, b] = [letter "i", X "p", X "q", X "a", X "b"]
          val same = Equal (value i, value j)
          fun go_for (input as (j, n, x)) parts z known =
            let
              fun go [] _ known results =
                    let val run = translated known results input z
                        val there = join [set_of_value known z, run, works_for known known z]
                    in is (has_result_for input) (witness (value z, "ct.z", there_is input (v "ct.z")) (is (there_is input (value z)) there)) end
                | go (part :: rest) (name :: names) known results =
                    open_result_for name known part (by known (all_results (#3 part))) (fn a => fn b => fn c =>
                      go rest names (a :: c :: known) (result_of (tr, translation_input part, X name) b :: results))
                | go _ _ _ _ = raise Fail "expressions_translated"
            in go parts ["z1", "z2"] known [] end
          (* the two cases: the letter is j, or it is not. For the first, all is proved for i, and then j is put for it *)
          fun two x (part_yes, z_yes) (part_no, z_no) =
            let
              val goal = has_result_for (j, n, x)
              val yes =
                let val th = go_for (i, n, x) part_yes z_yes (letter_is_not_new "i" :: known)
                in discharge same (Q.replace [assume same] th goal) end
              val no = discharge (Not same) (go_for (j, n, x) part_no z_no (assume (Not same) :: letter_is_not_new "i" :: known))
            in by [yes, no] goal end
          val th = case k of
              0 => go_for (j, n, bottom) [] bottom known
            | 1 => two i ([], T.same_as (n, n3)) ([], T.same_as (n, i))
            | 2 => go_for (j, n, to (p, q)) [(j, n1, p), (j, n1, q)] (to (z1, z2)) known
            | 3 => go_for (j, n, member_of (a, b)) [(j, n1, a), (j, n2, b)] (T.atom (z1, z2)) known
            | 4 => two (all (i, p)) ([(n0, n1, p)], all (i, z1)) ([(j, n1, p)], all (i, z1))
            | _ => two (class_of (i, p)) ([(n0, n1, p)], T.is_class (n, i, z1)) ([(j, n1, p)], T.is_class (n, i, z1))
        in close ["ct.j", "ct.n"] (given jn th) end
      val goals = #goals expressions property
    in #induction expressions property (ListPair.mapEq (fn (goal, k) => prove goal (step k)) (goals, List.tabulate (6, fn k => k))) end

  (* ==== what the facts of a proof in Stage04 say about the translations ====
     For a fact with the number n and the parts ps, and the facts y of the translated proof: the parts are expressions or lists, and for all sets
     that the programs give for the parts, the facts of T.facts_of are in y. The names of the variables in it begin with "w." *)
  fun is_list l = Exists ("ct.z", conj [Set (v "ct.z"), gives (ls, value (list_input l), v "ct.z")])
  fun replaced_in (a, b) p = if p = a then b else case p of D (c, d) => D (replaced_in (a, b) c, replaced_in (a, b) d) | C (n, c) => C (n, replaced_in (a, b) c) | _ => p
  fun w_name x = "w." ^ x
  val new_facts = [(12, ["p"]), (13, ["k", "p"]), (14, ["i", "k", "p"]), (15, ["t", "i", "k", "x", "y"]), (16, ["l"]), (17, ["p", "l"]), (18, ["i", "l"]), (19, ["l", "m"]), (20, ["l", "p"])]
  fun parts_of_new n = #2 (valOf (List.find (fn (m, _) => m = n) new_facts))
  (* kind: the condition for the part k. values: the names, each with its program and the input. runs: what else the program gives *)
  type value_case = {kind : pattern option, values : (string * (term * pattern)) list, facts : pattern list, runs : (pattern * pattern) list}
  fun value_case n kind : value_case =
    let
      val parts = parts_of_new n
      fun part x = if x = "i" then letter "i" else if x = "k" then valOf kind else X x
      val facts = T.facts_of (C (n, Tr.tuple (List.map part parts)))
      val values = List.mapPartial (fn x => if List.exists (fn y => x = y) parts then NONE else Option.map (fn (f, a) => (x, (v f, D (X f, a)))) (T.value_of x))
        (distinct (List.concat (List.map variables_in facts)))
      val runs = if n <> 14 then [] else List.map (fn (m, x) => (translation_input (letter "i", m, X "p"), X x)) (if kind = SOME bottom then [(n1, "p0")] else [(n1, "p1"), (n2, "p2")])
      val names = List.map (fn x => (x, X (w_name x))) (parts @ List.map #1 values)
      fun there p = put_known names (replaced_in (letter "i", X "i") p)
    in {kind = kind, values = List.map (fn (x, (f, a)) => (w_name x, (f, there a))) values, facts = List.map there facts, runs = List.map (fn (a, z) => (there a, there z)) runs} end
  val value_cases = List.map (fn (n, _) => (n, List.map (value_case n) (if n >= 13 andalso n <= 15 then [SOME bottom, SOME nil_pattern] else [NONE]))) new_facts
  fun found_parts n ps = ListPair.zipEq (List.map w_name (parts_of_new n), ps)
  (* the cases for these parts *)
  fun cases_for n ps : value_case list =
    let val there = put_known (found_parts n ps)
    in List.map (fn {kind, values, facts, runs} => {kind = kind, values = List.map (fn (x, (f, a)) => (x, (f, there a))) values, facts = List.map there facts,
         runs = List.map (fn (a, z) => (there a, there z)) runs}) (#2 (valOf (List.find (fn (m, _) => m = n) value_cases))) end
  fun part_of n ps x = #2 (valOf (List.find (fn (y, _) => y = w_name x) (found_parts n ps)))
  fun kind_is k p = Equal (value k, value p)
  fun case_hyps ({values, ...} : value_case) = List.map (Set o v o #1) values @ List.map (fn (x, (f, a)) => gives (f, value a, v x)) values
  fun case_facts ({facts, runs, ...} : value_case) y = List.map (fn p => occ (value p, y)) facts @ List.map (fn (a, z) => gives (tr, value a, value z)) runs
  fun case_formula k y (this as {kind, values, ...} : value_case) =
    let val all = every (List.map #1 values) (chain (case_hyps this) (conj (case_facts this y)))
    in case kind of NONE => all | SOME p => Implies (kind_is k p, all) end
  fun static_parts n ps =
    let val part = part_of n ps
        fun ex x = is_expression (value (part x)) fun li x = is_list (part x)
    in case n of
         12 => [ex "p"] | 13 => [ex "p"] | 14 => [ex "p", Or (kind_is (part "k") bottom, kind_is (part "k") nil_pattern)] | 15 => [ex "t", ex "x", ex "y"]
       | 16 => [li "l"] | 17 => [ex "p", li "l"] | 18 => [li "l"] | 19 => [li "l", li "m"] | _ => [li "l", ex "p"] end
  fun kind_part n ps = if n >= 13 andalso n <= 15 then part_of n ps "k" else nil_pattern
  fun prop_parts n ps y = static_parts n ps @ List.map (case_formula (kind_part n ps) y) (cases_for n ps)
  fun prop n ps y = conj (prop_parts n ps y)
  fun parts_of_pattern 1 a = [a] | parts_of_pattern i (D (a, b)) = a :: parts_of_pattern (i - 1) b | parts_of_pattern _ _ = raise Fail "parts_of_pattern"
  fun parts_of_fact p = case p of C (n, a) => (n, parts_of_pattern (List.length (parts_of_new n)) a) | _ => raise Fail "parts_of_fact"

  (* ---- (to (p, q)) is an expression only if q is one ---- *)
  val to_parts =
    let
      val [p, q] = List.map X ["ct.p", "ct.q"]
      val goal = is_expression (value q)
      fun property x = every ["ct.p", "ct.q"] (chain [Set (value p), Set (value q), Equal (value x, value (to (p, q)))] goal)
      val prop_x = ("ct.x", property (X "ct.x"))
      fun step k known =
        let
          val hyps = [Set (value p), Set (value q), Equal (value (case k of 0 => bottom | 1 => letter "i" | 2 => to (X "p", X "q") | 3 => member_of (X "a", X "b")
            | 4 => all (letter "i", X "p") | _ => class_of (letter "i", X "p")), value (to (p, q)))]
          fun split_all h = case statement h of
              Implies (Implies (_, Implies (_, False)), False) => split_all (and_left h) @ split_all (and_right h) | _ => [h]
          val here = List.map assume hyps @ List.concat (List.map split_all known)
          val e = List.nth (here, 2)
          fun other (n, a) = by [not_equal (n, value a) (2, value (D (p, q))) [set_of_value here a, set_of_value here (D (p, q))], e] goal
          val th = case k of
              0 => other (0, K No_parts) | 1 => other (1, X "i") | 3 => other (3, D (X "a", X "b")) | 4 => other (4, D (letter "i", X "p")) | 5 => other (7, D (letter "i", X "p"))
            | _ =>
                let
                  val (one, two) = (D (X "p", X "q"), D (p, q))
                  val both = by (pair_parts (number 2, value one) (number 2, value two) :: number_set 2 :: e :: [set_of_value here one, set_of_value here two]) (Equal (value one, value two))
                  val last = by (pair_parts (v "p", v "q") (value p, value q) :: both :: here) (Equal (v "q", value q))
                in Q.replace [last] (by here (is_expression (v "q"))) goal end
        in close ["ct.p", "ct.q"] (given hyps th) end
      val goals = #goals expressions prop_x
    in #induction expressions prop_x (ListPair.mapEq (fn (goal, k) => prove goal (step k)) (goals, List.tabulate (6, fn k => k))) end

  (* ==== the program for a new rule ====
     A law for each part T.rule_parts: if the premises say what prop says for the facts y of the steps s, then the program ct.stepK gives steps s1 for s,
     which prove y1, and the result of the rule says what prop says for y1 *)
  fun pattern_of t =
    case t of
      Pair_tree (Number n, a) => C (n, pattern_of a) | Pair_tree (a, b) => D (pattern_of a, pattern_of b) | Nothing => K No_parts
    | Set_tree (Variable x) => X x | Set_tree t => (case List.find (fn p => t = value p) [bottom, nil_pattern, n0, n1, n2, n3] of SOME p => p | NONE => K t) | Number n => K (number n) | _ => raise Fail "pattern_of"
  fun find_fact name known p = case List.find (fn h => statement h = p) known of SOME h => h | NONE => raise Fail ("a fact is not there: " ^ name)
  val new_law_of = (fn (p : class_part) => class_law (v (#name (#part p))) {part = #part p, different = #different p, q0_works = uses_q0 (#commands (hd (#layers p)))} (new_names ""))
  type rule_case = {name : string, number : int, found : (string * pattern) list, variables : string list, extra : formula list, premises : pattern list, result : pattern,
    different : (pattern * pattern) list}
  fun rule_case ({number, when, part} : T.rule_part) : rule_case =
    let
      val {variables, different, premises, result} : rule = List.nth (StageRules.stage04_rules, number)
      val found = case when of SOME (X a, b) => [(a, b)] | NONE => if number = 75 then [("k", nil_pattern)] else [] | _ => raise Fail "rule_case"
      val there = put_known found
      val extra = if List.exists (fn k => k = number) [71, 74] andalso not (isSome when) then [differ_formula (X "j", X "i")] else []
    in {name = #name (#part part), number = number, found = found, variables = List.filter (fn x => not (List.exists (fn (y, _) => x = y) found)) variables, extra = extra,
        premises = List.map there premises, result = there result, different = List.map (fn (a, b) => (there a, there b)) different} end
  fun premise_formula y p = case p of C (n, _) => if n < 12 then occ (value p, y) else let val (n, ps) = parts_of_fact p in prop n ps y end | _ => raise Fail "premise_formula"
  fun values_env number found = put_known found (T.values_of_rule number)
  fun step_input number found s = Ordered (Ordered (lib, value (values_env number found)), s)
  val step_v4 = v o T.step_name
  fun step_result (number, found, result) (s1, y1) =
    let val (n, ps) = parts_of_fact result
    in [Set s1, Set y1, correct (s1, y1), gives (step_v4 number, step_input number found sv, s1), extends (yv, y1), prop n ps y1] end
  fun there_is_step all = Exists (s1_name, Exists (y1_name, conj (step_result all (v s1_name, v y1_name))))
  fun has_step all (s1, y1) ths =
    let val body = step_result all
        val th = witness (y1, y1_name, conj (body (s1, v y1_name))) (join (ListPair.mapEq (fn (p, th) => is p th) (body (s1, y1), ths)))
    in is (there_is_step all) (witness (s1, s1_name, Exists (y1_name, conj (body (v s1_name, v y1_name)))) th) end
  fun rule_hyps ({variables, different, premises, extra, ...} : rule_case) =
    List.map (Set o v) variables @ [Set sv, Set yv, correct (sv, yv)] @ List.map differ_formula different @ extra @ List.map (premise_formula yv) premises
  fun rule_formula (this as {number, found, variables, result, ...} : rule_case) = every (variables @ ["tr.s", "tr.y"]) (chain (rule_hyps this) (there_is_step (number, found, result)))
  fun does_rule number = does (coded (T.new_rule_program number), step_v4 number)
  (* f (x) is y and z, so they are equal. known: that all are sets *)
  fun same_result known (f, x) (y, one) (z, two) = cut [by known (Set f), set_of_value known x, set_of_value known y, by known (Set (v z)), one, two] (values one_result [f, value x, value y, v z])
  fun new_rule_law (rule_part as {part, ...} : T.rule_part) =
    let
      val this as {name, number = rule_no, found, variables, premises, result, different, extra, ...} = rule_case rule_part
      val hyps = rule_hyps this
      val known = List.map assume hyps
      val sets = List.take (known, List.length variables)
      val [s_set, y_set, right] = List.take (List.drop (known, List.length variables), 3)
      fun turned (a, b) = let val e = Equal (value b, value a) in discharge e (by [assume (differ_formula (a, b)), turn (assume e)] False) end
      fun letters_differ (a, b) =
        let val e = Equal (value (letter a), value (letter b))
        in discharge e (by [by (pair_parts (number 1, v a) (number 1, v b) :: number_set 1 :: assume e :: sets) (Equal (v a, v b)), assume (differ_formula (X a, X b))] False) end
      val letters = if List.null extra then List.concat (List.map (fn (a, b) => [assume (differ_formula (a, b)), turned (a, b)]) different)
        else [letters_differ ("j", "i"), let val e = Equal (value (letter "i"), value (letter "j")) in discharge e (by [letters_differ ("j", "i"), turn (assume e)] False) end]
      val kinds = not_equal (0, No_parts) (5, No_parts) [no_parts_set, no_parts_set]
      val kinds = [kinds, let val e = Equal (value nil_pattern, value bottom) in discharge e (by [kinds, turn (assume e)] False) end]
      val basic = sets @ [s_set, y_set, right] @ List.map letter_is_not_new variables @ letters @ kinds @ List.map assume extra
      (* what the premises say without the values *)
      val premise_ths = ListPair.zipEq (premises, List.drop (known, List.length known - List.length premises))
      fun parts_of (p, th) = let val (n, ps) = parts_of_fact p val qs = prop_parts n ps yv in (n, ps, ListPair.mapEq (fn (q, th) => is q th) (qs, split (is (conj qs) th) (List.length qs))) end
      val (old, new) = List.partition (fn (C (n, _), _) => n < 12 | _ => false) premise_ths
      val new = List.map parts_of new
      fun statics (n, ps, ths) = List.take (ths, List.length (static_parts n ps))
      val static_facts = List.concat (List.map statics new)
      val static_facts = if rule_no <> 97 then static_facts else
        let val both = find_fact "p -> q" static_facts (is_expression (value (to (X "p", X "q"))))
        in cut [set_of_value sets (X "p"), set_of_value sets (X "q"), Q.reflexive (value (to (X "p", X "q")))] (values (use both (values to_parts [value (to (X "p", X "q"))])) [v "p", v "q"]) :: static_facts end
      val basic = basic @ static_facts
      (* the values that are needed *)
      val {vars, needs, equations, different = law_differ, others, env, makes, ...} : named_law = new_law_of part
      val {part = {needs = raw_needs, makes = raw_makes, ...}, ...} : class_part = part
      fun facts_of p = case p of C (n, _) => if n < 12 then [p] else T.facts_of p | _ => []
      val same = if rule_no = 75 then ["pi", "p1i", "p2i"] else []
      val names = List.filter (fn x => isSome (T.value_of x) andalso not (List.exists (fn y => x = y) (same @ variables)))
        (distinct (variables_in env @ List.concat (List.map variables_in (List.concat (List.map facts_of (result :: premises))))))
      val there = put_known found
      val goal = there_is_step (rule_no, found, result)
      fun open_values [] known results = body known results
        | open_values (x :: xs) known results =
            let val (f, a) = valOf (T.value_of x)
                val input = D (X f, there a)
            in if f = T.list_name then
                 let val D (_, l) = input
                 in take x (find_fact "is_list" basic (is_list l)) (fn h =>
                      open_values xs (and_left h :: known) (result_of (ls, input, X x) (is (gives (ls, value input, v x)) (and_right h)) :: results)) end
               else
                 let val D (_, D (j, D (n, e))) = input
                     val th = is (all_results e) (use (find_fact "is_expression" basic (is_expression (value e))) (values expressions_translated [value e]))
                 in open_result_for x known (j, n, e) th (fn a => fn b => fn c => open_values xs (a :: c :: known) (result_of (tr, input, X x) b :: results)) end end
      (* for the parts ps: the case for this kind, with the patterns for its values, and the theorems (gives (f, a, value)) *)
      and case_values known results n ps =
        let
          val k = kind_part n ps
          fun one (this as {kind, values, ...} : value_case) =
            if isSome kind andalso kind <> SOME k then (this, NONE)
            else (this, SOME (List.map (fn (x, (f, a)) => let val (t, th) = translate known results (f, a) val p = pattern_of t in (x, (p, is (gives (f, value a, value p)) th)) end) values))
        in List.map one (cases_for n ps) end
      and instance p found = put_known found p
      and body known results =
        let
          (* first the premises that give more results: put for a letter that is absent *)
          fun use_premise only_runs (n, ps, ths) (known, results, facts) =
            if only_runs <> (n = 14) then (known, results, facts) else
              let
                val case_ths = List.drop (ths, List.length (static_parts n ps))
                fun one ((this as {kind, facts = ps', runs, ...} : value_case, SOME vals), th) =
                      let
                        val th = if isSome kind then use (Q.reflexive (value (kind_part n ps))) th else th
                        val zs = List.map (fn (_, (p, _)) => p) vals
                        val th = cut (List.map (set_of_value known) zs @ List.map (fn (_, (_, th)) => th) vals) (values th (List.map value zs))
                        val found = List.map (fn (x, (p, _)) => (x, p)) vals
                        val count = List.length ps' + List.length runs
                        val all = split th count
                        val made = ListPair.map (fn (p, th) => let val p = instance p found in (p, is (occ (value p, yv)) th) end) (ps', all)
                        val more = ListPair.mapEq (fn ((a, z), th) => let val z = instance z found in (value a, env_tree z, is (gives (tr, value a, value z)) th) end) (runs, List.drop (all, List.length ps'))
                      in (made, more) end
                  | one _ = ([], [])
                val all = ListPair.mapEq one (case_values known results n ps, case_ths)
              in (known, List.concat (List.map #2 all) @ results, List.concat (List.map #1 all) @ facts) end
          val start = (known, results, List.map (fn (p, th) => (p, is (occ (value p, yv)) th)) old)
          val after = List.foldl (fn (p, all) => use_premise true p all) start new
          val (known, results, facts) = List.foldl (fn (p, all) => use_premise false p all) after new
          val all_known = known @ List.map #2 facts
          (* the law of the part *)
          val values_found = List.map (fn x => (x, X x)) (List.filter (fn x => not (List.exists (fn (y, _) => x = y) equations)) vars)
          val values_found = List.foldl (fn ((x, q), found) => found @ [(x, put_known found q)]) values_found equations
          fun value_for x = case List.find (fn (y, _) => x = y) values_found of SOME (_, p) => p | NONE => raise Fail "new_rule_law: no value"
          val law = assume (named_formula (new_law_of part))
          val th = values law (List.map (value o value_for) vars @ [sv, yv])
          val th = cut (List.map (set_of_value known o value_for) vars @ [s_set, y_set, right] @
            List.map (fn p => let val p = put_known values_found p in case List.find (fn (q, _) => p = q) facts of SOME (_, th) => th | NONE => raise Fail "new_rule_law: a fact is needed" end) needs @
            List.map (fn (x, q) => Q.reflexive (value (value_for x))) equations @
            List.map (fn (a, b) => find_fact "different" basic (differ_formula (put_known values_found a, put_known values_found b))) law_differ @
            List.map (fn _ => find_fact "works" known (works (X "q0"))) others) th
          val part_input = value (put_known values_found env)
          val all = (v name, part_input, sv, yv, List.map (value o put_known values_found) makes)
        in open_result all (is (result_formula all) th) (fn (s1, y1) => fn a :: b :: c :: run :: ext :: made =>
             let
               val made = ListPair.mapEq (fn (p, th) => (p, is (occ (value p, y1)) th)) (raw_makes, made)
               val known = a :: known
               (* the run of the program *)
               val raw_env = (case env of D (_, e) => D (T.library, e) | _ => raise Fail "new_rule_law: env")
               val run = Q.replace [assume is_library] run (gives (v name, Ordered (value raw_env, sv), s1))
               val names = library_names @ [T.tr_name, T.list_name] @ List.map (fn {part = {part = {name, ...}, ...}, ...} : T.rule_part => name) (T.parts_for rule_no)
               fun unfold _ t x = if t = v name then (Set_tree s1, run) else case List.find (fn (y, _, _) => tree_term x = y) results of
                   SOME (_, z, th) => (z, th) | NONE => raise Fail "new_rule_law: a run"
               val input = Pair_tree (env_tree (put_known found (T.rule_env rule_no)), Set_tree sv)
               val (_, th) = run_program {known = basic @ known @ List.map set_of_name names @ no_parts_set :: List.tabulate (12, number_set) @ digits_sets, unfold = unfold}
                 (List.map (Any o v) names) (T.new_rule_program rule_no) input
               val th = cut [th] (values (assume (does_rule rule_no)) [tree_term input, s1])
               val run = Q.replace [turn (assume is_library)] th (gives (step_v4 rule_no, step_input rule_no found sv, s1))
               (* what is said about the result *)
               val (n, ps) = parts_of_fact result
               fun list_there l =
                 case List.find (fn h => statement h = is_list l) basic of
                   SOME h => h
                 | NONE => let val (t, th) = translate known results (ls, list_input l) val p = pattern_of t
                           in is (is_list l) (witness (value p, "ct.z", conj [Set (v "ct.z"), gives (ls, value (list_input l), v "ct.z")]) (join [set_of_value known p, th])) end
               fun static p =
                 case List.find (fn h => statement h = p) basic of
                   SOME h => h
                 | NONE => (case List.find (fn x => is_expression (value x) = p) ps of
                       SOME x => is p (expression_of (known @ basic) x)
                     | NONE => (case List.find (fn x => is_list x = p) ps of SOME l => list_there l | NONE => by (Q.reflexive (value bottom) :: Q.reflexive (value nil_pattern) :: basic) p))
               val k = kind_part n ps
               fun case_proof (this as {kind, values, ...} : value_case, NONE) =
                     let val SOME p = kind in discharge (kind_is k p) (by (assume (kind_is k p) :: kinds) (every (List.map #1 values) (chain (case_hyps this) (conj (case_facts this y1))))) end
                 | case_proof (this as {kind, values, facts, runs}, SOME vals) =
                     let
                       val hyps = case_hyps this
                       val here = List.map assume hyps
                       val inner = here @ known
                       val equal = ListPair.mapEq (fn ((x, (f, a)), (_, (p, th))) => same_result (inner @ List.map set_of_name [T.tr_name, T.list_name]) (f, a) (p, th) (x, find_fact "result" here (gives (f, value a, v x)))) (values, vals)
                       val found = List.map (fn (x, (p, _)) => (x, p)) vals
                       fun fact p = let val p = instance p found in case List.find (fn (q, _) => p = q) made of SOME (_, th) => th | NONE => raise Fail "new_rule_law: a fact is not made" end
                       fun more (a, z) = let val (t, th) = translate known results (tr, a) in is (gives (tr, value a, value (instance z found))) th end
                       val th = Q.replace equal (join (List.map fact facts @ List.map more runs)) (conj (case_facts this y1))
                       val th = close (List.map #1 values) (given hyps th)
                     in if isSome kind then discharge (kind_is k (valOf kind)) th else th end
               val cases = List.map case_proof (case_values known results n ps)
               val says = join (List.map static (static_parts n ps) @ cases)
             in has_step (rule_no, found, result) (s1, y1) [a, b, c, run, ext, says] end
           | _ => raise Fail "new_rule_law") end
      val th = open_values names basic []
    in is (rule_formula this) (close (variables @ ["tr.s", "tr.y"]) (given hyps (is goal th))) end
  val new_rule_laws = List.map (fn p => (p, new_rule_law p)) T.rule_parts

  (* ---- a law for each new rule, without the cases ---- *)
  val stage04_rule = fn k => List.nth (StageRules.stage04_rules, k) : rule
  fun whole_rule k : rule_case =
    let val {variables, different, premises, result} = stage04_rule k
    in {name = "", number = k, found = [], variables = variables, extra = [], premises = premises, result = result, different = different} end
  fun whole_rule_law k =
    let
      val this as {variables, result, ...} = whole_rule k
      val hyps = rule_hyps this
      val known = List.map assume hyps
      val goal = there_is_step (k, [], result)
      val laws = List.mapPartial (fn (p as {number, ...} : T.rule_part, th) => if number = k then SOME (rule_case p, th) else NONE) new_rule_laws
      (* equations: for the variables in found *)
      fun by_law (this : rule_case, th) equations more =
        let
          fun there p = case List.find (fn h => statement h = p) (more @ known) of
              SOME h => h
            | NONE => (case List.mapPartial (fn h => SOME (Q.replace equations h p) handle Fail _ => NONE) (List.drop (known, List.length known - List.length (#premises this))) of
                h :: _ => h | [] => raise Fail "whole_rule_law: a premise")
          val th = cut (List.map there (rule_hyps this)) (values th (List.map v (#variables this) @ [sv, yv]))
        in Q.replace (List.map turn equations) th goal end
      val th = case laws of
          [law] => by_law law [] []
        | [same, other] =>
            let val [(x, p)] = #found (#1 same)
                val e = Equal (v x, value p)
                val yes = discharge e (by_law same [assume e] [])
                val no_law = case #found (#1 other) of
                    [] => let val e' = Not e in discharge e' (by_law other [] [assume e']) end
                  | [(x, p)] => let val e' = Equal (v x, value p) in discharge e' (by_law other [assume e'] []) end
                  | _ => raise Fail "whole_rule_law"
                val either = if List.null (#found (#1 other)) then [] else
                  List.concat (List.mapPartial (fn (p, h) => case p of C (14, a) => let val (n, ps) = parts_of_fact p in SOME (List.take (split h (List.length (prop_parts n ps yv)), 2)) end | _ => NONE)
                    (ListPair.zip (#premises this, List.drop (known, List.length known - List.length (#premises this)))))
            in by (yes :: no_law :: either) goal end
        | _ => raise Fail "whole_rule_law"
    in is (rule_formula this) (close (variables @ ["tr.s", "tr.y"]) (given hyps th)) end
  val whole_rule_laws = List.map (fn k => (k, whole_rule_law k)) T.new_rules

  (* ---- what is known about all facts L of a proof in Stage04, when its translation proves y. An old fact, with a number below 12, is in y too ---- *)
  val fact_numbers = List.tabulate (21, fn n => n)
  fun part_names n = List.map (fn x => "v." ^ x) (if n < 12 then ["x"] else parts_of_new n)
  fun said n ps y = if n < 12 then occ (value (C (n, hd ps)), y) else prop n ps y
  fun fact_with n ps = value (C (n, Tr.tuple ps))
  fun all_good n (L, y) =
    let val xs = part_names n in every xs (chain (List.map (Set o v) xs @ [occ (fact_with n (List.map X xs), L)]) (said n (List.map X xs) y)) end
  val y2_name = "tr.y'"
  val y2v = v y2_name
  (* parts, y, tr.y': if y gets longer, the same is said *)
  val values_of_theorem = values
  fun grow_law n =
    let
      val xs = part_names n
      val ps = List.map X xs
      val hyps = List.map (Set o v) xs @ [extends (yv, y2v), said n ps yv]
      val known = List.map assume hyps
      val sets = List.take (known, List.length xs)
      val [ext, th] = List.drop (known, List.length xs)
      fun move sets p th = moved ext (value p) (set_of_value sets p) th
      val new =
        if n < 12 then move sets (C (n, hd ps)) th
        else
          let
            val count = List.length (static_parts n ps)
            val ths = split th (List.length (prop_parts n ps yv))
            fun one (this as {kind, values, facts, runs} : value_case, th) =
              let
                val hyps = case_hyps this
                val here = List.map assume hyps
                val th = case kind of SOME p => use (assume (kind_is (kind_part n ps) p)) th | NONE => th
                val th = cut here (values_of_theorem th (List.map (v o #1) values))
                val all = split th (List.length facts + List.length runs)
                val all = ListPair.map (fn (p, th) => move (here @ sets) p th) (facts, all) @ List.drop (all, List.length facts)
                val th = close (List.map #1 values) (given hyps (is (conj (case_facts this y2v)) (join all)))
              in case kind of SOME p => discharge (kind_is (kind_part n ps) p) th | NONE => th end
          in join (List.take (ths, count) @ ListPair.mapEq one (cases_for n ps, List.drop (ths, count))) end
    in close (xs @ ["tr.y", y2_name]) (given hyps (is (said n ps y2v) new)) end
  val grow_laws = List.map grow_law fact_numbers
  (* the list L gets one more fact r, and y gets longer. third: what is said if a fact with the number n is r *)
  val r0 = v "tr.r" and L0 = v "tr.l"
  fun good_longer n (r, r_set, L_set) (good, ext) third =
    let
      val xs = part_names n
      val ps = List.map X xs
      val sets = List.map set_of_name xs
      val fact = fact_with n ps
      val fact_set = set_of_value sets (C (n, Tr.tuple ps))
      val h = occ (fact, Cons (r, L0))
      val goal = said n ps y2v
      val either = cut [fact_set, r_set, L_set, assume h] (values Lists_.in_cons [fact, r, L0])
      val e = Equal (fact, r)
      val h' = occ (fact, L0)
      val before_it = cut (sets @ [assume h']) (values good (List.map v xs))
      val later = discharge h' (cut (sets @ [ext, before_it]) (values (List.nth (grow_laws, n)) (List.map v xs @ [yv, y2v])))
    in close xs (given (List.map (Set o v) xs @ [h]) (by [either, discharge e (is goal (third (ps, sets) (assume e))), later] goal)) end
  val number_v = v "tr.k"
  fun numbers_differ (m, n) =
    if m < n then less (m, n) else let val e = Equal (number m, number n) in discharge e (by [less (n, m), turn (assume e)] False) end
  val long_hyps = fn n => [Set L0, all_good n (L0, yv), extends (yv, y2v)]
  (* tr.k, tr.r, tr.l, tr.y, tr.y': the new fact (k, r) has another number than n *)
  fun good_other n =
    let
      val hyps = [Set number_v, Set r0, Not (Equal (number n, number_v))] @ long_hyps n
      val [k_set, r_set, differ, L_set, good, ext] = List.map assume hyps
      val r = Ordered (number_v, r0)
      val th = good_longer n (r, by [pair_set (number_v, r0), k_set, r_set] (Set r), L_set) (good, ext) (fn (ps, sets) => fn e =>
        by [by (pair_parts (number n, value (Tr.tuple ps)) (number_v, r0) :: number_set n :: set_of_value sets (Tr.tuple ps) :: [e, k_set, r_set, differ]) False] (said n ps y2v))
    in close ["tr.k", "tr.r", "tr.l", "tr.y", y2_name] (given hyps (is (all_good n (Cons (r, L0), y2v)) th)) end
  (* the parts, tr.l, tr.y, tr.y': it has the number n *)
  fun good_same n =
    let
      val ws = List.map (fn x => "tr.w." ^ x) (part_names n)
      val qs = List.map X ws
      val r = fact_with n qs
      val hyps = List.map (Set o v) ws @ long_hyps n @ [said n qs y2v]
      val known = List.map assume hyps
      val w_sets = List.take (known, List.length ws)
      val [L_set, good, ext, new] = List.drop (known, List.length ws)
      val th = good_longer n (r, set_of_value w_sets (C (n, Tr.tuple qs)), L_set) (good, ext) (fn (ps, sets) => fn e =>
        let
          val (vts, ts) = (List.map value ps, List.map value qs)
          val both = by (pair_parts (number n, value (Tr.tuple ps)) (number n, value (Tr.tuple qs)) :: number_set n :: e ::
            [set_of_value sets (Tr.tuple ps), set_of_value w_sets (Tr.tuple qs)]) (Equal (value (Tr.tuple ps), value (Tr.tuple qs)))
          val equal = List.map (fn (x, t) => by (both :: tuple_parts vts ts @ tuple_sets vts @ tuple_sets ts @ sets @ w_sets) (Equal (x, t))) (ListPair.zipEq (vts, ts))
        in Q.replace (List.map turn equal) new (said n ps y2v) end)
    in close (ws @ ["tr.l", "tr.y", y2_name]) (given hyps (is (all_good n (Cons (r, L0), y2v)) th)) end
  val goods_other = List.map good_other fact_numbers
  val goods_same = List.map good_same fact_numbers

  (* ==== one step of a proof in Stage04 ==== *)
  (* the digits of the numbers of rules here have one more than those in Stage03 *)
  fun digits4_tree k = digits_tree (digits T.width4 k)
  val digits4_sets = List.map (fn k => is (Set (T.digits4 k)) (digits_tree_set (digits4_tree k))) T.new_rules
  val digits4_differ = digits_differ_for T.width4

  (* what a translation of the steps s is, if they prove L *)
  fun translation_parts (s, L) (s1, y1) = [Set s1, Set y1, correct (s1, y1), gives (loop, Ordered (loop, s), s1)] @ List.map (fn n => all_good n (L, y1)) fact_numbers
  fun translated all = Exists (s1_name, Exists (y1_name, conj (translation_parts all (v s1_name, v y1_name))))
  fun has_translation all (s1, y1) ths =
    let val body = translation_parts all
        val th = witness (y1, y1_name, conj (body (s1, v y1_name))) (join (ListPair.mapEq (fn (p, th) => is p th) (body (s1, y1), ths)))
    in is (translated all) (witness (s1, s1_name, Exists (y1_name, conj (body (v s1_name, v y1_name)))) th) end
  fun open_translation all th proof =
    let val (s1, y1) = new_pair ()
    in take s1 th (fn h => take y1 h (fn h =>
         let val ps = translation_parts all (v s1, v y1)
         in proof (v s1, v y1) (ListPair.mapEq (fn (p, th) => is p th) (ps, split h (List.length ps))) end)) end
  fun step_body ts = case ts of [s, L] => translated (s, L) | _ => raise Fail "step_body"
  val step_programs = lib_name :: List.map T.step_name T.new_rules
  val step_sets = List.map set_of_name step_programs
  val old_rules = List.length StageRules.stage03_rules
  fun one_more_step k known =
    let
      val {variables, result, ...} = stage04_rule k
      val {sets, s_set, l_set, differ, premises} = clause_known StageRules.stage04_rules k known
      val values_term = value (Tr.tuple (List.map X variables))
      val values_set = set_of_value sets (Tr.tuple (List.map X variables))
      val d_set = is (Set (T.digits4 k)) (digits_tree_set (digits4_tree k))
      val step = Ordered (T.digits4 k, values_term)
      val step_set = by [pair_set (T.digits4 k, values_term), d_set, values_set] (Set step)
      val r = value result
      val r_set = set_of_value sets result
      val (longer_s, longer_l) = (Cons (step, cs), Cons (r, cl))
      val s_new = by [code_set 6 [step, cs], step_set, s_set] (Set longer_s)
      val l_new = by [code_set 6 [r, cl], r_set, l_set] (Set longer_l)
      val before_it = is (translated (cs, cl)) (from_tuple step_body [cs, cl] (s_set :: l_set :: known))
      val (n, arg) = fact_parts result
      fun parts p = let val (n, a) = fact_parts p in if n < 12 then (n, [a]) else parts_of_fact p end
      val (_, ps) = parts result
      val one = Pair_tree (digits4_tree k, env_tree (Tr.tuple (List.map X variables)))
      val steps = cons_tree (one, Set_tree cs)
      val th = open_translation (cs, cl) before_it (fn (s1, y1) => fn ths =>
        let
          val s1_set :: y1_set :: right :: run_rest :: goods = ths
          val premises_said = List.map (fn (p, in_l) =>
            let val (n, ps) = parts p
            in is (premise_formula y1 p) (cut (List.map (set_of_value sets) ps @ [in_l]) (values (List.nth (goods, n)) (List.map value ps))) end) premises
          (* the translation is now s2 and proves y2. new: what is said about the new fact *)
          fun finish (s2, y2) (s2_set, y2_set, right2, ext) inner new =
            let
              val known = s1_set :: s2_set :: s_set :: step_set :: d_set :: values_set :: sets @ digits_sets @ digits4_sets
              val differ = if k < old_rules then List.map (fn j => digits4_differ (k, j)) T.new_rules else List.mapPartial (fn j => if j = k then NONE else SOME (digits4_differ (k, j))) T.new_rules
              val (_, th) = run_program {known = known @ differ @ program_sets @ step_sets, unfold = fn _ => fn _ => fn _ => (Set_tree s2, inner ())}
                (List.map (Any o v) step_programs) T.step_named (Pair_tree (one, Set_tree s1))
              val run_step = is (gives (step_v, Ordered (step, s1), s2)) (cut [th] (values (assume does_step) [Ordered (step, s1), s2]))
              val run = runs_loop known (s1, run_rest) steps (s2, run_step)
              val part_sets = List.map (set_of_value sets) ps
              fun good m =
                is (all_good m (longer_l, y2)) (if m = n then cut (part_sets @ [l_set, List.nth (goods, m), ext, new]) (values (List.nth (goods_same, m)) (List.map value ps @ [cl, y1, y2]))
                  else cut [number_set n, set_of_value sets arg, numbers_differ (m, n), l_set, List.nth (goods, m), ext] (values (List.nth (goods_other, m)) [number n, value arg, cl, y1, y2]))
            in has_translation (longer_s, longer_l) (s2, y2) ([s2_set, y2_set, right2, is (gives (loop, Ordered (loop, longer_s), s2)) run] @ List.map good fact_numbers) end
          val basic = sets @ [s1_set, y1_set]
        in
          if k < old_rules then
            let val law = cut (basic @ differ @ premises_said @ [right]) (values (step_law k) (List.map v variables @ [s1, y1]))
            in case split law 5 of
                 [s2_set, y2_set, right2, ext, there] => finish (Cons (Ordered (Tr.digits_term k, values_term), s1), Cons (r, y1)) (s2_set, y2_set, right2, ext)
                   (fn () => raise Fail "one_more_step") (is (said n ps (Cons (r, y1))) there)
               | _ => raise Fail "one_more_step" end
          else
            let
              val law = cut (basic @ right :: differ @ premises_said) (values (#2 (valOf (List.find (fn (j, _) => j = k) whole_rule_laws))) (List.map v variables @ [s1, y1]))
              fun parts_there (s2, y2) = [Set s2, Set y2, correct (s2, y2), gives (step_v4 k, step_input k [] s1, s2), extends (y1, y2), said n ps y2]
              val law = is (Exists (s1_name, Exists (y1_name, conj (parts_there (v s1_name, v y1_name))))) law
              val (s2, y2) = new_pair ()
            in take s2 law (fn h => take y2 h (fn h =>
                 let val ps = parts_there (v s2, v y2)
                 in case ListPair.mapEq (fn (p, th) => is p th) (ps, split h (List.length ps)) of
                      [s2_set, y2_set, right2, run, ext, new] => finish (v s2, v y2) (s2_set, y2_set, right2, ext) (fn () => run) new
                    | _ => raise Fail "one_more_step" end)) end
        end)
    in to_tuple step_body [longer_s, longer_l] [s_new, l_new] th end
  val no_steps_law =
    let
      val (_, th) = run_program {known = program_sets, unfold = no_unfold} [Any loop, Any step_v] loop_named (Pair_tree (Program (Any loop), nil_tree))
      val run = cut [th] (values (assume does_loop) [Ordered (loop, Nil), Nil])
      val nil_set = code_set 5 []
      val right = by [List.nth (#closed target, 0), by [pair_set (Nil, Nil), nil_set] (Set (Ordered (Nil, Nil)))] (correct (Nil, Nil))
      fun nothing n =
        let val xs = part_names n
            val fact = C (n, Tr.tuple (List.map X xs))
            val sets = List.map (Set o v) xs
            val h = occ (value fact, Nil)
        in is (all_good n (Nil, Nil)) (close xs (given (sets @ [h]) (by [cut [set_of_value (List.map assume sets) fact] (values Lists_.not_in_nil [value fact]), assume h] (said n (List.map X xs) Nil)))) end
    in to_tuple step_body [Nil, Nil] [nil_set] (has_translation (Nil, Nil) (Nil, Nil) ([nil_set, nil_set, right, run] @ List.map nothing fact_numbers)) end
  (* s, L: if s is a correct proof in Stage04 of what is in L, then step_body [s, L] *)
  val every_step = over_tuples [sv, yv] source step_body ((fn _ => no_steps_law) :: List.tabulate (List.length StageRules.stage04_rules, one_more_step))

  (* ==== the whole program ====
     pf.p, tr.steps, tr.facts: for a formula p that has no class terms and a correct proof s in Stage04, which proves p from no assumptions, and
     proves that p is such a formula, the program gives a correct proof in Stage03 that proves p from no assumptions *)
  val p_name = "tr.formula"
  val xp = X p_name
  val old_formula = C (12, xp)
  val from_nothing = C (20, D (nil_pattern, xp))
  val proved_there = C (8, D (nil_pattern, xp))
  fun conclusion (translator, results, correct_source, correct_target, listed_in) =
    let
      fun occ (t, l) = In (Ordered (t, l), listed_in)
      val (s1, y1) = (v s1_name, v y1_name)
    in every ["tr.steps", "tr.facts", p_name] (chain [Set all_s, Set all_l, Set (value xp), In (Ordered (all_s, all_l), correct_source), occ (value old_formula, all_l), occ (value from_nothing, all_l)]
         (Exists (s1_name, Exists (y1_name, conj [Set s1, Set y1, In (Ordered (s1, y1), correct_target), In (Triple (translator, Ordered (value xp, all_s), s1), results),
           occ (value proved_there, y1)])))) end
  val program_with_loop = T.translator_with loop
  val named_law =
    let
      val hyps = [Set all_s, Set all_l, Set (value xp), In (Ordered (all_s, all_l), c2), occ (value old_formula, all_l), occ (value from_nothing, all_l)]
      val known = List.map assume hyps
      val [s_set, l_set, p_set, correct_s, is_old, is_proved] = known
      val all = is (translated (all_s, all_l)) (from_tuple step_body [all_s, all_l] (use correct_s (values every_step [Ordered (all_s, all_l)]) :: known))
      val goal = Exists (s1_name, Exists (y1_name, conj [Set (v s1_name), Set (v y1_name), correct (v s1_name, v y1_name),
        gives (coded program_with_loop, Ordered (value xp, all_s), v s1_name), occ (value proved_there, v y1_name)]))
      val th = open_translation (all_s, all_l) all (fn (s1, y1) => fn ths =>
        let
          val s1_set :: y1_set :: right :: run :: goods = ths
          fun prop_of n ps there = split (is (prop n ps y1) (cut (List.map (set_of_value known) ps @ [there]) (values (List.nth (goods, n)) (List.map value ps)))) (List.length (prop_parts n ps y1))
          val [is_ex, old_said] = prop_of 12 [xp] is_old
          val said_20 = List.last (prop_of 20 [nil_pattern, xp] is_proved)
          val p0 = X "tr.p0"
          val there = is (all_results xp) (use is_ex (values expressions_translated [value xp]))
        in open_result_for "tr.p0" known (n0, n1, xp) there (fn p0_set => fn gives_p0 => fn _ =>
             let
               val sets = p0_set :: known
               val results = [result_of (tr, translation_input (n0, n1, xp), p0) gives_p0]
               val (_, nil_run) = translate sets results (ls, list_input nil_pattern)
               val nil_run = is (gives (ls, value (list_input nil_pattern), Nil)) nil_run
               (* the facts for these values *)
               fun facts_for n ps vals th =
                 let
                   val [this as {values = xs, facts, ...}] = cases_for n ps
                   val zs = List.map (fn (x, _) => #2 (valOf (List.find (fn (y, _) => x = y) vals))) xs
                   val found = ListPair.zipEq (List.map #1 xs, zs)
                   val hyps = List.map (fn z => set_of_value sets z) zs @ List.map (fn z => if z = p0 then gives_p0 else nil_run) zs
                   val all = split (cut hyps (values_of_theorem th (List.map value zs))) (List.length facts)
                 in ListPair.mapEq (fn (p, th) => let val p = put_known found p in (p, is (occ (value p, y1)) th) end) (facts, all) end
               val facts = facts_for 12 [xp] [("w.p0", p0)] old_said @ facts_for 20 [nil_pattern, xp] [("w.p0", p0), ("w.l0", nil_pattern)] said_20
               (* the last step: modus ponens *)
               val {variables, premises, result, ...} = List.nth (StageRules.stage03_rules, 36) : rule
               val found = [("l", nil_pattern), ("q", xp), ("p", p0)]
               fun there p = case List.find (fn (q, _) => p = q) facts of SOME (_, th) => th | NONE => raise Fail "named_law: a fact"
               val law = cut (List.map (set_of_value sets o #2) found @ [s1_set, y1_set] @ List.map (there o put_known found) premises @ [right])
                 (values (step_law 36) (List.map (fn x => value (put_known found (X x))) variables @ [s1, y1]))
               val [s2_set, y2_set, right2, _, new] = split law 5
               val step = Ordered (Tr.digits_term 36, value (Tr.tuple (List.map (fn x => put_known found (X x)) variables)))
               val (s2, y2) = (Cons (step, s1), Cons (value (put_known found result), y1))
               fun unfold _ t _ = if t = loop then (Set_tree s1, run) else if t = tr then (env_tree p0, gives_p0) else raise Fail "named_law: a run"
               val (_, run2) = run_program {known = s1_set :: sets @ program_sets @ step_sets @ List.map set_of_name [T.tr_name, T.list_name] @ digits_sets @ no_parts_set :: List.tabulate (12, number_set), unfold = unfold}
                 [Any loop, Any tr] program_with_loop (Pair_tree (env_tree xp, Set_tree all_s))
               fun body (s1, y1) = [Set s1, Set y1, correct (s1, y1), gives (coded program_with_loop, Ordered (value xp, all_s), s1), occ (value proved_there, y1)]
               val ths = ListPair.mapEq (fn (p, th) => is p th) (body (s2, y2), [s2_set, y2_set, right2, run2, new])
             in is goal (witness (s2, s1_name, Exists (y1_name, conj (body (v s1_name, v y1_name)))) (witness (y2, y1_name, conj (body (s2, v y1_name))) (join ths))) end) end)
    in close ["tr.steps", "tr.facts", p_name] (given hyps th) end

  (* ==== the programs for their names ====
     [WHY] The programs without names are large terms, and the laws of the parts are about many of them. So first each assumption about a name x is
     proved from the equation (x = its program), where this program still has the names of others. Then only these equations are left. At the end
     the programs are put in for the names, first for those that no other program uses *)
  val whole_programs = [(loop_name, loop_named), (step_name, T.step_named)] @ List.map (fn k => (T.step_name k, T.new_rule_program k)) T.new_rules
  val value_programs = [(T.list_name, T.list_program), (T.tr_name, T.translation_program)]
  val part_programs = List.concat (List.map (fn ({layers, ...} : class_part) => List.map (fn p => (#name p, Tr.program_of p)) layers) T.class_parts)
  val with_programs = whole_programs @ value_programs @ List.rev part_programs
  fun program_is (x, prog) = Equal (v x, coded prog)
  val constant_sets = digits_sets @ List.map pattern_set [bottom, nil_pattern, n0, n1, n2, n3] @ numbers
  (* what is known about the name x from its equation: make (its program), so make x *)
  fun from_equation (x, prog) make th = with_equal make (coded prog, v x) (turn (assume (program_is (x, prog)))) th
  (* the names of programs in prog. [WHY] With only these sets each step is fast *)
  fun set_from (x, prog) =
    let val names = List.filter (fn y => free y (Set (coded prog))) (lib_name :: List.map #1 with_programs @ basic_names)
    in from_equation (x, prog) Set (prog_set (List.map set_of_name names @ (if x = step_name then digits4_sets else []) @ constant_sets) prog) end
  fun does_from (x, prog) = from_equation (x, prog) (fn f => does (coded prog, f)) (does_itself_too (coded prog))
  (* the laws of a part or a layer, for its name, in both forms in which they are used *)
  fun part_facts x =
    let
      fun find [] = NONE
        | find ((part as {different, layers, ...} : class_part, laws) :: rest) =
            (case List.find (fn (_, (name, _)) => name = x) (ListPair.zipEq (layers, laws)) of
               NONE => find rest
             | SOME (layer : part, (name, law)) =>
                 let
                   val q0_works = uses_q0 (#commands (hd layers))
                   val prog = (name, Tr.program_of layer)
                   val raw = class_law (v name) {part = layer, different = different, q0_works = q0_works} (new_names "")
                   val used = case List.find (fn (y, _) => x = y) laws_as_used of SOME (_, law) => law | NONE => as_used q0_works raw
                 in SOME [(named_formula raw, fn () => from_equation prog (fn f => named_formula (for_program f raw)) (#law law)),
                          (named_formula used, fn () => from_equation prog (fn f => named_formula (for_program f used)) (#law (moved_law law (#others used))))] end)
    in find laws_of_parts end
  fun facts_about (x, prog) =
    case part_facts x of SOME facts => facts | NONE => [(does (coded prog, v x), fn () => does_from (x, prog))]
  (* the assumptions of th that are among these formulas, from their proofs. Each proof is made only if it is needed *)
  fun prove_needed facts th =
    List.foldl (fn ((p, proof), th) => if List.exists (fn q => p = q) (assumptions th) then use (proof ()) (discharge p th) else th) th facts
  val prove_assumptions = prove_needed o List.map (fn th => (statement th, fn () => th))
  (* the library is a pair of pairs of programs, so it is a set *)
  val library_set = with_equal Set (value T.library, lib) (turn (assume is_library)) (pattern_set T.library)
  val with_equations_only =
    let
      val th = List.foldl (fn (p, th) => prove_needed (facts_about p) th) named_law with_programs
      val th = prove_assumptions (List.map #2 finds_laws) th
      fun sets programs th = List.foldl (fn (p, th) => prove_needed [(Set (v (#1 p)), fn () => set_from p)] th) th programs
    in sets (value_programs @ List.rev part_programs) (prove_assumptions [library_set] (sets whole_programs th)) end      (* the users first *)
  (* the program for the name x, that has no other of these names any more, into th and into the equations of the programs that use it.
     [WHY] So the programs that others use come first, and the theorem itself changes only in the last steps *)
  fun put_in (x, th) =
    let
      fun program p = case p of Defined ("=", [Variable y, t]) => if x = y then SOME t else NONE | _ => NONE
      val t = case List.mapPartial program (assumptions th) of [t] => t | _ => raise Fail ("put_in: not one equation for " ^ x)
      val equation = Equal (v x, t)
      val users = List.filter (fn p => p <> equation andalso free x p) (assumptions th)
      val th = use (Q.reflexive t) (values (generalisation x (discharge equation (given users th))) [t])
    in List.foldl (fn (_, th) => case statement th of Implies (p, _) => use (assume p) th | _ => raise Fail "put_in") th users end
  val without_program_names =
    List.foldl put_in with_equations_only (List.map #1 part_programs @ [T.tr_name, T.list_name, lib_name] @ List.rev (List.map #1 whole_programs))
  val translator_correct =
    let
      val (th, entries) = basic_entries without_program_names
      (* run_program assumes that a constant that it gives, here F, is a set *)
      val th = about_results (prove_assumptions [pattern_set bottom] (put_entries entries th))
      val source_clauses = correct_clauses oc StageRules.stage04_rules
      val th = List.foldl (fn (m, th) => with_class m th) th (List.map K_.P.M.meaning
        [("tr.cr", Clauses.Least target_clauses, target_clauses), ("tr.c2", Clauses.Least source_clauses, source_clauses), ("pf.oc", Listed, listed_clauses),
         ("ct.ex", Clauses.Least expression_clauses, expression_clauses)])
    in is (conclusion (coded T.translator, Results, CorrectSteps StageRules.stage04_rules, CorrectSteps StageRules.stage03_rules, Listed)) th end

  (* tr.steps, tr.facts, tr.formula: and the checker for Stage03 accepts these steps, and p is in its result. accepted: what
     CompleteChecker.accepted_law says about the rules of Stage03 *)
  fun accepted_translation (s1, y1) =
    [Set s1, Set y1, In (Triple (coded T.translator, Ordered (value xp, all_s), s1), Results), In (Triple (coded (checker StageRules.stage03_rules), s1, y1), Results),
      In (Ordered (value proved_there, y1), Listed)]
  val kept_hyps = [Set all_s, Set all_l, Set (value xp), In (Ordered (all_s, all_l), CorrectSteps StageRules.stage04_rules),
    In (Ordered (value old_formula, all_l), Listed), In (Ordered (value from_nothing, all_l), Listed)]
  fun theorems_kept accepted =
    let
      val th = cut (List.map assume kept_hyps) (values translator_correct [all_s, all_l, value xp])
      val (s1, y1) = new_pair ()
      val th = take s1 th (fn h => take y1 h (fn h =>
        let
          val [s1_set, y1_set, right, run, there] = split h 5
          val (s1, y1) = (v s1, v y1)
          val checked = cut [s1_set, y1_set, right] (values accepted [s1, y1])
          val all = is (conj (accepted_translation (s1, y1))) (join [s1_set, y1_set, run, checked, there])
        in witness (s1, s1_name, Exists (y1_name, conj (accepted_translation (v s1_name, v y1_name)))) (witness (y1, y1_name, conj (accepted_translation (s1, v y1_name))) all) end))
    in is (every ["tr.steps", "tr.facts", p_name] (chain kept_hyps (Exists (s1_name, Exists (y1_name, conj (accepted_translation (v s1_name, v y1_name)))))))
      (close ["tr.steps", "tr.facts", p_name] (given kept_hyps th)) end
end;
