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
                 val run = run prog [a, assume (Set f)] (fn t => if t = f then (Set_tree s1, run') else raise Fail "one_command_law: a program")
               in has_result (coded prog, here, sv, yv, List.map value new) (s1, y1) (a :: b :: c :: is (gives (coded prog, Ordered (here, sv), s1)) run :: rest) end
             | _ => raise Fail "one_command_law")) end
    end
  (* others: about the variables with other names *)
  and substitute_all found p = List.foldl (fn ((x, a), p) => if is_program x then p else substitute (value a, x, p)) p found
end;
