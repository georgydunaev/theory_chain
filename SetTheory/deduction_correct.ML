(* theory_chain/SetTheory/deduction_correct.ML: the result of the program in deduction_translator.ML is always correct, proved in Stage04.
   Load after step_translation.ML and deduction_translator.ML. Untrusted: each step is made by S. *)
functor DeductionCorrect (structure Before : STAGE03 structure S : STAGE04 where type stage03 = Before.theorem
                          val definitions : Kernel.theorem list) =
struct
  structure D = DeductionTranslator
  (* of StepTranslation only the parts are used that are not about dropped facts: here no list of a sequent is left *)
  structure Common = StepTranslation (structure Before = Before structure S = S val definitions = definitions
    val source_rules = StageRules.stage01_rules val target_rules = Stage00Rules.stage00_rules
    val dropped = StageRules.list val main_rule = 38
    val programs = D.names val basic_parts = D.basic_parts
    val step_named = D.step_named
    val translator = D.translator)
  open Terms S Common.W.K_.P.M.H.Tools.Rules Common.W.K_.P.M Names Common.W.K_.P.M.H CodeNames QuantifierNames ProgramNames ProofNames CheckerNames CorrectNames Common.W.K_.P Common.W.K_ Common.W Common
  type recursion = D.recursion
  val [xd, xl, xm, xi, xa, xb, xc, xp, xq, xz, x1, x2, x3] = List.map X ["d", "l", "m", "i", "a", "b", "c", "p", "q", "z", "z1", "z2", "z3"]

  (* ---- the relation "z is (l => p)", said without a program: the triples (l, p, z) in im ---- *)
  val chain_clauses = Stage00Rules.chain_clauses
  val im = v "tr.im"
  val chains = I.assumed im chain_clauses
  fun is_chain (l, x, z) = In (Triple (l, x, z), im)
  val [vd, vl, vx, vz] = List.map v ["d", "l", "x", "z"]
  val [vd', vl', vx', vz'] = List.map v ["d'", "l'", "x'", "z'"]
  val chain_nil =                                          (* x *)
    close ["x"] (given [Set vx] (by (values (List.nth (#closed chains, 0)) [vx] :: code_set 5 [] :: assume (Set vx) :: triple_set (Nil, vx, vx)) (is_chain (Nil, vx, vx))))
  val chain_cons =                                         (* d, l, x, z *)
    let val hyps = List.map Set [vd, vl, vx, vz] @ [is_chain (vl, To (vd, vx), vz)]
    in close ["d", "l", "x", "z"] (given hyps (by (values (List.nth (#closed chains, 1)) [vd, vl, vx, vz] :: code_set 6 [vd, vl] :: triple_set (Cons (vd, vl), vx, vz) @
         List.map assume hyps) (is_chain (Cons (vd, vl), vx, vz)))) end
  (* and back: x, z: if z is (nil => x), then it is x *)
  val chain_nil_back =
    let
      val hyps = [Set vx, Set vz, is_chain (Nil, vx, vz)]
      val known = code_set 5 [] :: List.map assume hyps
      val goal = Equal (vz, vx)
      val th = use (List.last known) (I.by_cases chains chain_clauses (Triple (Nil, vx, vz)) goal (fn n => fn h =>
        case n of
          0 => let val equal = by (h :: triple_parts (Nil, vx, vz) (Nil, vx', vx') @ known) (And (Equal (vx, vx'), Equal (vz, vx')))
               in Q.transitive (and_right equal) (Q.symmetric (and_left equal)) end
        | _ => by (h :: code_set 6 [vd', vl'] :: codes_law "nil and cons" [vd', vl'] :: triple_parts (Nil, vx, vz) (Cons (vd', vl'), vx', vz') @ known) goal))
    in close ["x", "z"] (given hyps th) end
  (* d, l, x, z *)
  val chain_cons_back =
    let
      val hyps = List.map Set [vd, vl, vx, vz] @ [is_chain (Cons (vd, vl), vx, vz)]
      val known = code_set 6 [vd, vl] :: List.map assume hyps
      val goal = is_chain (vl, To (vd, vx), vz)
      val th = use (List.last known) (I.by_cases chains chain_clauses (Triple (Cons (vd, vl), vx, vz)) goal (fn n => fn h =>
        case n of
          0 => by (h :: code_set 5 [] :: codes_law "nil and cons" [vd, vl] :: turned (Cons (vd, vl), Nil) :: triple_parts (Cons (vd, vl), vx, vz) (Nil, vx', vx') @ known) goal
        | _ =>
            let
              val equal = by (h :: code_set 6 [vd', vl'] :: codes_law "cons" [vd, vl, vd', vl'] :: triple_parts (Cons (vd, vl), vx, vz) (Cons (vd', vl'), vx', vz') @ known)
                (conj [Equal (vl, vl'), Equal (vd, vd'), Equal (vx, vx'), Equal (vz, vz')])
            in Q.replace (List.map Q.symmetric (split equal 4)) (by [h] (is_chain (vl', To (vd', vx'), vz'))) goal end))
    in close ["d", "l", "x", "z"] (given hyps th) end

  (* the same four laws, with the terms that the values of patterns are *)
  val nil_pattern = C (5, K No_parts)
  fun cons (p, l) = C (6, D (p, l))
  fun to_v (s, t) = Ordered (number 2, Ordered (s, t)) fun cons_v (s, t) = Ordered (number 6, Ordered (s, t))
  val nil_v = value nil_pattern
  val nil_there = is (every ["x"] (chain [Set vx] (is_chain (nil_v, vx, vx)))) chain_nil
  val nil_back = is (every ["x", "z"] (chain [Set vx, Set vz, is_chain (nil_v, vx, vz)] (Equal (vz, vx)))) chain_nil_back
  val four_sets = List.map Set [vd, vl, vx, vz]
  val (shorter, longer) = (is_chain (vl, to_v (vd, vx), vz), is_chain (cons_v (vd, vl), vx, vz))
  val cons_there = is (every ["d", "l", "x", "z"] (chain (four_sets @ [shorter]) longer)) chain_cons
  val cons_back = is (every ["d", "l", "x", "z"] (chain (four_sets @ [longer]) shorter)) chain_cons_back

  (* ---- the program for this relation: for each list l and each p it has one value ---- *)
  val imp = v D.imp_name
  val does_imp = does (coded D.imp_program, imp)
  fun implies_input (l, p) = Ordered (imp, Ordered (l, p))
  fun value_parts (l, p) z = [Set z, is_chain (l, p, z), gives (imp, implies_input (l, p), z), Forall ("tr.w", Implies (Set (v "tr.w"), Implies (is_chain (l, p, v "tr.w"), Equal (v "tr.w", z))))]
  fun has_value (l, p) = Exists ("tr.v", conj (value_parts (l, p) (v "tr.v")))
  fun has_values l = Forall ("tr.p", Implies (Set tp, has_value (l, tp)))
  fun value_is (l, p) z ths = is (has_value (l, p)) (witness (z, "tr.v", conj (value_parts (l, p) (v "tr.v")))
    (join (ListPair.mapEq (fn (p, th) => is p th) (value_parts (l, p) z, ths))))
  val imp_set = assume (Set imp)
  val w = v "tr.w"
  val values_nil =
    let
      val sets = [assume (Set tp), imp_set]
      val (_, run) = run_program {known = sets, unfold = no_unfold} [Any imp] D.imp_program (Pair_tree (Program (Any imp), Pair_tree (nil_tree, Set_tree tp)))
      val run = cut [run] (values (assume does_imp) [implies_input (nil_v, tp), tp])
      val only = close ["tr.w"] (given [Set w, is_chain (nil_v, tp, w)] (cut (hd sets :: List.map assume [Set w, is_chain (nil_v, tp, w)]) (values nil_back [tp, w])))
    in is (has_values nil_v) (close ["tr.p"] (given [Set tp] (value_is (nil_v, tp) tp [hd sets, cut [hd sets] (values nil_there [tp]), run, only]))) end
  (* d, l *)
  val values_cons =
    let
      val sets = List.map (assume o Set) [vd, vl, tp]
      val h = has_values vl
      val more = to_v (vd, tp)
      val more_set = set_of_value sets (Tr.to (X "d", X "tr.p"))
      val th = take "tr.z" (cut [more_set] (values (assume h) [more])) (fn h =>
        let
          val z = v "tr.z"
          val [z_set, there, run, only] = ListPair.mapEq (fn (p, th) => is p th) (value_parts (vl, more) z, split h 4)
          val (_, run) = run_program {known = z_set :: imp_set :: sets, unfold = fn _ => fn _ => fn _ => (Set_tree z, run)} [Any imp] D.imp_program
            (Pair_tree (Program (Any imp), Pair_tree (cons_tree (Set_tree vd, Set_tree vl), Set_tree tp)))
          val run = cut [run] (values (assume does_imp) [implies_input (cons_v (vd, vl), tp), z])
          val hyps = [Set w, is_chain (cons_v (vd, vl), tp, w)]
          val only = close ["tr.w"] (given hyps (cut [assume (hd hyps), cut (sets @ List.map assume hyps) (values cons_back [vd, vl, tp, w])] (values only [w])))
        in value_is (cons_v (vd, vl), tp) z [z_set, cut (sets @ [z_set, there]) (values cons_there [vd, vl, tp, z]), run, only] end)
    in close ["d", "l"] (given [Set vd, Set vl, h] (is (has_values (cons_v (vd, vl))) (close ["tr.p"] (given [Set tp] th)))) end

  (* ==== what holds for all formulas e of a list l: (f e) occurs in y ==== *)
  type family = {f : term -> term, vars : string list}     (* vars: the variables in f, beside e *)
  val as_formula : family = {f = fn e => Ordered (number 0, e), vars = []}
  val as_not_free : family = {f = fn e => Ordered (number 1, Ordered (v "i", e)), vars = ["i"]}
  val itself : family = {f = fn e => e, vars = []}
  val te = v "tr.e"
  fun all_in ({f, ...} : family) (l, y) = Forall ("tr.e", Implies (Set te, Implies (occ (te, l), occ (f te, y))))
  fun family_set ({f, vars} : family) e =                  (* for a set e *)
    let val sets = List.map assume (Set e :: List.map (Set o v) vars)
        val th = by (pair_set (number 0, e) :: number_set 0 :: pair_set (v "i", e) :: pair_set (number 1, Ordered (v "i", e)) :: number_set 1 :: sets) (Set (f e))
    in discharge (Set e) th end
  (* vars, l, y, and the longer list tr.y': the same for this list *)
  val yv' = v "tr.y'"
  fun move_law (family as {f, vars} : family) =
    let val hyps = List.map (Set o v) vars @ [all_in family (vl, yv), extends (yv, yv')]
        val known = List.map assume hyps
        val here = [Set te, occ (te, vl)]
        val hs = List.map assume here
        val th = cut hs (values (List.nth (known, List.length vars)) [te])
        val th = moved (List.last known) (f te) (use (hd hs) (family_set family te)) th
    in close (vars @ ["l", "tr.y", "tr.y'"]) (given hyps (is (all_in family (vl, yv')) (generalisation "tr.e" (given here th)))) end
  (* vars, d, l, y: from the list with d in front: (f d) occurs in y, and the same for the list l *)
  fun split_law (family as {f, vars} : family) =
    let val hyps = List.map (Set o v) vars @ [Set vd, Set vl, all_in family (cons_v (vd, vl), yv)]
        val known = List.map assume hyps
        val all = List.last known
        val sets = List.map (assume o Set) [vd, vl, te]
        fun there t th = cut [by sets (Set t), is (occ (t, cons_v (vd, vl))) th] (values all [t])
        val first = there vd (Lists_.first_in sets (vd, vl))
        val rest = close ["tr.e"] (given [Set te, occ (te, vl)] (there te (cut [assume (occ (te, vl))]
          (by (Lists_.later_in sets (te, vd, vl) :: sets) (Implies (occ (te, vl), occ (te, Cons (vd, vl))))))))
    in close (vars @ ["d", "l", "tr.y"]) (given hyps (is (And (occ (f vd, yv), all_in family (vl, yv))) (and_intro first rest))) end
  val [moves_formula, moves_free] = List.map move_law [as_formula, as_not_free]
  val [split_formula, split_free, split_itself] = List.map split_law [as_formula, as_not_free, itself]
  datatype which = Formulas_of | Not_free_in               (* the two families in the laws below. The second is for the variable i *)
  fun family_in which = all_in (case which of Formulas_of => as_formula | Not_free_in => as_not_free)
  (* move, as law_of_commands needs it, for the families of these lists. All other assumptions are not about y *)
  fun move_families list (y, y1) ext h =
    let fun find [] = h
          | find ((which, l) :: rest) =
              if statement h <> family_in which (value l, y) then find rest
              else case which of
                  Formulas_of => cut [h, ext] (values moves_formula [value l, y, y1])
                | Not_free_in => cut [assume (Set (v "i")), h, ext] (values moves_free [v "i", value l, y, y1])
    in find list end

  (* ==== the programs that go through a list ====
     What each does for the list L, a pattern: for all params and all values, if these are sets, if a value z with (z, (l, x)) is (l => x), and if
     const holds, then the program works for the input (L, more), for all steps that prove needs, and for which the families hold *)
  type about = {name : string, more : pattern, params : string list, values_of : pattern -> (string * (pattern * pattern)) list,
    needs : pattern list, makes : pattern list, const : pattern -> formula list, moving : pattern -> (which * pattern) list}
  fun every_case ({name, more, params, values_of, const, ...} : about) l =
    {vars = params @ List.map #1 (values_of l), hyps = List.map (fn (z, (l, x)) => is_chain (value l, value x, v z)) (values_of l) @ const l}
  (* the law for given params and values: found has patterns for their names. prog: K or X for the program *)
  fun works_at ({name, more, needs, makes, moving, ...} : about) prog l found =
    {vars = [] : string list, f = v name, env = D (prog, D (l, put_known found more)), needs = List.map (put_known found) needs,
     extra = fn y => List.map (fn (which, l) => family_in which (value (put_known found l), y)) (moving l), makes = List.map (put_known found) makes}
  fun by_name ({name, ...} : about) = X name
  fun by_value ({name, ...} : about) = K (v name)
  fun law_at (about : about) l =
    let val {vars, hyps} = every_case about l
    in every vars (chain (List.map (Set o v) vars @ hyps) (law_formula (works_at about (by_value about) l []))) end
  (* the first n premises of th from known *)
  fun fill known 0 th = th
    | fill known n th = (case statement th of
        Implies (p, _) => fill known (n - 1) (cut [case List.find (fn h => statement h = p) known of SOME h => h | NONE => by known p] th)
      | _ => raise Fail "fill")
  (* the same from th: law_at about l. known: the premises, sets: about the variables *)
  fun use_law_at (about : about) l found (sets, known) th =
    let
      val {vars, hyps} = every_case about l
      val ts = List.map (fn x => put_known found (X x)) vars
      val th = values th (List.map value ts)
      val th = fill known (List.length hyps) (cut (List.map (set_of_value sets) ts) th)
    in is (law_formula (works_at about (by_value about) l found)) th end
  fun simple ({name, more, needs, ...} : recursion) params zs makes moving : about =
    {name = name, more = more, params = params, values_of = fn l => List.map (fn (z, x) => (z, (l, x))) zs, needs = needs, makes = makes,
     const = fn _ => [], moving = moving}
  fun formulas_of l = [(Formulas_of, l)]
  val about_form = simple D.form ["p"] [("z", xp)] [Tr.is_formula xz] formulas_of
  val about_lift = simple D.lift_all ["p"] [("z", xp)] [Stage00Rules.is_theorem xz] formulas_of
  val about_compose = simple D.compose_all ["a", "b", "c"] [("z1", xa), ("z2", xb), ("z3", xc)] [Stage00Rules.is_theorem (Tr.to (x1, Tr.to (x2, x3)))] formulas_of
  val about_general = simple D.general_all ["i", "a", "b"] [("z1", xa), ("z2", xb)] [Stage00Rules.is_theorem (Tr.to (Tr.all (xi, x1), x2))]
    (fn l => [(Formulas_of, l), (Not_free_in, l)])
  val about_occurs : about = {name = D.occurs_name, more = D.occurs_more, params = ["a", "p"], values_of = fn l => [("z", (l, xp))],
    needs = [Tr.is_formula xa, Tr.is_formula xp, Stage00Rules.is_theorem (Tr.to (xa, xp))], makes = [Stage00Rules.is_theorem xz],
    const = fn l => [occ (v "a", value l)], moving = formulas_of}
  val first_five = [about_form, about_lift, about_compose, about_general, about_occurs]
  (* what is proved for each list l by induction. For the last program, inside, the laws for the other list m are needed too *)
  fun first_laws l = conj (has_values (value l) :: List.map (fn about => law_at about l) first_five)
  val vm = v "m"
  val about_inside : about = {name = D.inside_name, more = D.inside_more, params = ["m", "p"], values_of = fn l => [("z", (l, xp)), ("z3", (xm, xp))],
    needs = [Tr.is_formula xp, Stage00Rules.is_theorem xz], makes = [Stage00Rules.is_theorem x3],
    const = fn l => [all_in itself (value l, vm), first_laws xm], moving = fn l => [(Formulas_of, l), (Formulas_of, xm)]}
  fun list_laws l = And (first_laws l, law_at about_inside l)

  (* ---- the program of a case, for the whole program ---- *)
  type cases = {name : string, named : prog, branches : (string * prog) list}
  fun cases_of name program : cases =
    let
      val found = ref ([] : (string * prog) list)
      val named = program (fn (x, prog) => (found := (x, prog) :: !found; Any (v x)))
    in {name = name, named = named, branches = !found} end
  fun does_cases ({name, named, ...} : cases) = does (coded named, v name)
  (* from the law of the program of the case branch, for the input as in spec: the same for the whole program, if the conditions hold *)
  fun whole_case (cases as {name, named, branches} : cases) branch ({vars, env, needs, extra, makes, ...} : law) law conditions =
    let
      fun spec f = {vars = vars, f = f, env = env, needs = needs, extra = extra, makes = makes}
      val all = conditions @ law_hyps (spec (v branch)) (sv, yv)
      val th = chosen (name, named, does_cases cases, name :: List.map #1 branches) (spec (v branch), branch) (List.map assume all)
      val th = List.foldl (fn ((x, prog), th) => put_program (x, coded prog) [set_proof (x, prog), (law_formula (spec (v branch)), law)] th)
        (discharge (does_cases cases) th) branches
      val th = case statement th of Implies (p, _) => use (assume p) th | _ => raise Fail "whole_case"
    in close (vars @ ["tr.s", "tr.y"]) (given all th) end

  (* ==== the laws for the empty list ==== *)
  fun recursion_cases (r : recursion) = cases_of (#name r) (fn branch => D.recursion_program branch r)
  val all_cases = List.map recursion_cases [D.form, D.lift_all, D.compose_all, D.general_all, D.inside] @ [cases_of D.occurs_name D.occurs_program]
  fun cases_for ({name, ...} : about) = valOf (List.find (fn c : cases => #name c = name) all_cases)
  (* goal: law_at about l. proof found_here known (s, y): the result, from the sets, what is known, and the hypotheses of the law *)
  fun prove_law (about : about) l outer proof =
    let
      val {vars, hyps} = every_case about l
      val sets = List.map (assume o Set o v) vars
      val spec = works_at about (by_value about) l []
      val inner_hyps = law_hyps spec (sv, yv)
      val inner = close ["tr.s", "tr.y"] (given inner_hyps (is (result_formula (v (#name about), value (#env spec), sv, yv, List.map value (#makes spec)))
        (proof (sets @ outer, List.map assume hyps) (List.map assume inner_hyps))))
    in is (law_at about l) (close vars (given (List.map (Set o v) vars @ hyps) (is (law_formula spec) inner))) end
  fun assumed_at about prog l found = assumed_law (works_at about prog l found)
  fun statement_at about l found = law_formula (works_at about (by_value about) l found)
  (* vars: those of the spec. commands with the given calls: (about, prog, l, found) *)
  fun commands_law all calls commands = law_with_formulas [] all calls commands
  (* also with the program that proves that p is a formula, for each p in the list formulas *)
  and law_with_formulas formulas (name, vars, env, needs, moving, more, makes) calls commands : law =
    let
      val formula_laws = List.map (fn p => let val {vars, f, env = _, needs, extra, makes} = works_spec p
        in assumed_law {vars = vars, f = f, env = D (K self, D (X i0, p)), needs = needs, extra = extra, makes = makes} end) formulas
      val more = List.map works formulas @ more
      val laws = formula_laws @ List.map (fn (about, prog, l, found) => assumed_at about prog l found) calls
      val consts = distinct_formulas (List.map (fn (about, _, l, found) => statement_at about l found) calls @ more)
      val spec = {vars = vars, f = name, env = env, needs = needs, extra = fn y => List.map (fn (which, l) => family_in which (value l, y)) moving @ consts, makes = makes}
      fun move (y, y1) ext h = move_families moving (y, y1) ext h
    in law_of_commands (names, laws @ basic_assumed, [], move) commands spec end
  and distinct_formulas ps = List.foldl (fn (p, qs) => if List.exists (fn q => q = p) qs then qs else qs @ [p]) [] (ps : formula list)
  fun nil_law (about as {name, more, params, needs, makes, moving, values_of, ...} : about, r : recursion) =
    let
      (* the values for the empty list are the formulas themselves *)
      val (same, other) = List.partition (fn (_, (l, _)) => l = nil_pattern) (values_of nil_pattern)
      val found = List.map (fn (z, (_, x)) => (z, x)) same
      val vars = params @ List.map #1 other
      val needs = distinct_patterns (List.map (put_known found) needs)
      val others = List.filter (fn (_, l) => l <> nil_pattern) (moving nil_pattern)
      val cases = cases_for about
      val {for_nil = branch, ...} = D.case_names name
      val calls = if List.null (#for_nil r) then [] else [(about_lift, K (v D.lift_all_name), xm, [("p", xp), ("z", x3)])]
      val law = commands_law (coded (D.nil_case r), vars, D (X name, D (nil_pattern, more)), needs, others, [], List.map (put_known found) makes) calls (#for_nil r)
      val whole = whole_case cases branch law (#law law) []
    in prove_law about nil_pattern [] (fn (sets, hyps) => fn inner =>
         let
           val equal = ListPair.map (fn ((z, (_, x)), h) => cut (List.map (set_of_value sets) [x, X z] @ [h]) (values nil_back [value x, v z])) (same, hyps)
           fun moved_to_x h = Q.replace equal h (List.foldl (fn ((z, x), p) => substitute (value x, z, p)) (statement h) found)
           val lifts = List.map (fn (about, _, l, found) => use_law_at about l found (sets, hyps) (List.nth (split (List.last hyps) 6, 2))) calls
           val th = fill (List.map moved_to_x inner @ inner @ lifts @ sets) (List.length (law_hyps {vars = vars, f = v name, env = #env law, needs = #needs law, extra = #extra law, makes = #makes law} (sv, yv)))
             (values whole (List.map v vars @ [sv, yv]))
         in Q.replace (List.map turn equal) th (result_formula (v name, value (D (X name, D (nil_pattern, more))), sv, yv, List.map value makes)) end) end
  val nil_five =
    let val nothing = values Lists_.not_in_nil [v "a"]
    in ListPair.map nil_law (List.take (first_five, 4), [D.form, D.lift_all, D.compose_all, D.general_all]) @
       [prove_law about_occurs nil_pattern [] (fn (sets, hyps) => fn _ =>
          let val th = by (is (Implies (Set (v "a"), Not (occ (v "a", nil_v)))) nothing :: sets @ hyps) False
          in by [th] (result_formula (v D.occurs_name, value (#env (works_at about_occurs (by_value about_occurs) nil_pattern []))  , sv, yv, List.map value (#makes about_occurs))) end)] end
  val laws_nil = is (list_laws nil_pattern) (and_intro (is (first_laws nil_pattern) (join (values_nil :: nil_five))) (nil_law (about_inside, D.inside)))

  (* ==== the laws for the list with one more formula d in front, from those for the list l ==== *)
  val longer_list = cons (xd, xl)
  fun with_d p = Tr.to (xd, p)
  (* the parts of the laws for a list *)
  fun parts_of_laws l th = let val th = is (first_laws l) th
    in case split th 6 of has :: laws => (is (has_values (value l)) has, ListPair.mapEq (fn (about, th) => (#name about, is (law_at about l) th)) (first_five, laws)) | _ => raise Fail "parts_of_laws" end
  fun law_named ({name, ...} : about) laws = #2 (valOf (List.find (fn (x, _) => x = name) laws))
  val outer_sets = List.map (assume o Set) [vd, vl]
  val laws_before = assume (list_laws xl)
  val (values_l, laws_l) = parts_of_laws xl (and_left laws_before)
  val inside_l = is (law_at about_inside xl) (and_right laws_before)
  (* from the values for the longer list to those for l *)
  fun shorter_chains sets list hyps =
    List.map (fn ((z, (_, x)), h) => cut (List.map (set_of_value sets) [xd, xl, x, X z] @ [h]) (values cons_back [vd, vl, value x, v z])) (ListPair.zip (list, hyps))
  (* the families for the longer list, for d and for l *)
  fun split_families sets y ths =
    List.concat (List.map (fn h =>
      if statement h = family_in Formulas_of (value longer_list, y) then let val th = cut (outer_sets @ [h]) (values split_formula [vd, vl, y]) in [and_left th, and_right th] end
      else if statement h = family_in Not_free_in (value longer_list, y) then
        let val th = cut (by sets (Set (v "i")) :: outer_sets @ [h]) (values split_free [v "i", vd, vl, y]) in [and_left th, and_right th] end
      else [h]) ths)
  fun as_spec ({vars, f, env, needs, extra, makes, ...} : law) = {vars = vars, f = f, env = env, needs = needs, extra = extra, makes = makes}
  fun law_size law = List.length (law_hyps (as_spec law) (sv, yv))
  fun cons_law (about as {name, more, params, needs, makes, moving, values_of, ...} : about, r : recursion, formulas, needs_d) =
    let
      val list = values_of longer_list
      val found = List.map (fn x => (x, with_d (X x))) formulas
      val vars = ["d", "l"] @ params @ List.map #1 list
      val {for_cons = branch, ...} = D.case_names name
      val law = commands_law (coded (D.cons_case r), vars, D (X name, D (longer_list, more)), needs @ Tr.is_formula xd :: needs_d, moving xl, [], makes) [(about, X name, xl, found)] (#for_cons r)
      val whole = whole_case (cases_for about) branch law (#law law) []
    in prove_law about longer_list outer_sets (fn (sets, hyps) => fn inner =>
         let val before_it = use_law_at about xl found (sets, shorter_chains sets list hyps) (law_named about laws_l)
         in fill (split_families sets yv inner @ before_it :: sets) (law_size law) (values whole (List.map v vars @ [sv, yv])) end) end
  val cons_four = List.map cons_law
    [(about_form, D.form, ["p"], []), (about_lift, D.lift_all, ["p"], []), (about_compose, D.compose_all, ["a", "b", "c"], []),
     (about_general, D.general_all, ["a", "b"], [Tr.fact R.not_free [xi, xd]])]

  (* a occurs in the list: it is d, or it occurs in l *)
  val cons_occurs =
    let
      val {name, more, needs, makes, ...} = about_occurs
      val vars = ["d", "l", "a", "p", "z"]
      val env = D (X name, D (longer_list, more))
      val {here, later, ...} = D.case_names name
      val e = Equal (vd, v "a")
      (* a is d *)
      val here_call = (about_lift, K (v D.lift_all_name), xl, [("p", Tr.to (xa, xp))])
      val here_law = commands_law (coded D.here_case, vars, env, needs, formulas_of xl, [], makes) [here_call] D.occurs_here
      val for_a = List.map (fn x => (x, if x = "d" then xa else X x)) vars
      val {f, extra, ...} = here_law
      val spec = {vars = ["l", "a", "p", "z"], f = f, env = Tr.put ((name, X name) :: for_a) env, needs = needs, extra = extra, makes = makes}
      val hyps = law_hyps spec (sv, yv)
      val same_law = with_law spec (close ["l", "a", "p", "z", "tr.s", "tr.y"] (given hyps
        (fill (List.map assume hyps) (law_size here_law) (values (#law here_law) (List.map (value o #2) for_a @ [sv, yv])))))
      val here_whole = whole_case (cases_for about_occurs) here same_law (#law same_law) []
      (* a is not d *)
      val later_call = (about_occurs, X name, xl, [("p", with_d xp)])
      val later_law = commands_law (coded D.later_case, vars, env, needs @ [Tr.is_formula xd], formulas_of xl, [], makes) [later_call] D.occurs_later
      val later_whole = whole_case (cases_for about_occurs) later later_law (#law later_law) [Not e]
    in prove_law about_occurs longer_list outer_sets (fn (sets, hyps) => fn inner =>
         let
           val chain = hd (shorter_chains sets (#values_of about_occurs longer_list) hyps)
           val there = List.last hyps
           val goal = result_formula (v name, value env, sv, yv, List.map value makes)
           val known = split_families sets yv inner
           val either = cut [by sets (Set (v "a")), hd outer_sets, List.nth (outer_sets, 1), there] (values Lists_.in_cons [v "a", vd, vl])
           val one =
             let
               val chain = Q.replace [assume e] chain (is_chain (vl, value (Tr.to (xa, xp)), vz))
               val lift = use_law_at about_lift xl [("p", Tr.to (xa, xp))] (sets, [chain]) (law_named about_lift laws_l)
               val th = fill (known @ lift :: sets) (law_size same_law) (values here_whole (List.map v (#vars same_law) @ [sv, yv]))
             in discharge e (Q.replace [turn (assume e)] th goal) end
           val two =
             let
               val in_l = by [either, assume (Not e), turned (v "a", vd)] (occ (v "a", vl))
               val before_it = use_law_at about_occurs xl [("p", with_d xp)] (sets, [chain, in_l]) (law_named about_occurs laws_l)
             in discharge (Not e) (fill (assume (Not e) :: known @ before_it :: sets) (1 + law_size later_law) (values later_whole (List.map v vars @ [sv, yv]))) end
         in by [one, two] goal end) end

  (* ==== computed values ==== *)
  fun gives_value (l, p) z = gives (imp, value (D (K imp, D (l, p))), z)
  (* has: has_values l. The value of the pattern p for the list l exists: proof z [z is a set, z is (l => p), the program gives z] only,
     where only says: each w that is (l => p) is z *)
  fun with_value name sets (l, p) has proof =
    take name (cut [set_of_value sets p] (values has [value p])) (fn h =>
      case split h 4 of
        [a, b, c, only] => proof (v name) [is (Set (v name)) a, is (is_chain (value l, value p, v name)) b, is (gives_value (l, p) (v name)) c] only
      | _ => raise Fail "with_value")
  (* z is a set, and it is (l => p). So the program gives it *)
  fun program_gives sets (l, p) z has (z_set, is_z) =
    with_value "tr.v'" sets (l, p) has (fn _ => fn ths => fn only => Q.replace [turn (cut [z_set, is_z] (values only [z]))] (List.nth (ths, 2)) (gives_value (l, p) z))

  (* ==== the last program, for the list with d in front ==== *)
  val cons_inside =
    let
      val {name, more, needs, makes, ...} = about_inside
      val vars = ["d", "l", "m", "p", "z", "z3", "z1", "z2"]
      val {for_cons = branch, ...} = D.case_names name
      val before_found = [("p", with_d xp), ("z3", x1)]
      (* the values: z1 is (m => (d -> p)), z2 is (m => d), z3 is (m => p) *)
      val computed = [("z1", with_d xp), ("z2", xd), ("z3", xp)]
      val calls_m = [(about_occurs, K (v D.occurs_name), xm, [("a", xd), ("p", xd), ("z", x2)]),
        (about_compose, K (v D.compose_all_name), xm, [("a", with_d xp), ("b", xd), ("c", xp)]),
        (about_form, K (v D.form_name), xm, [("p", xd), ("z", x2)]), (about_form, K (v D.form_name), xm, [("z", x3)])]
      val law = commands_law (coded (D.cons_case D.inside), vars, D (X name, D (longer_list, more)), needs @ [Tr.is_formula xd], [(Formulas_of, xl), (Formulas_of, xm)],
        List.map (fn (z, p) => gives_value (xm, p) (v z)) computed, makes) ((about_inside, X name, xl, before_found) :: calls_m) (#for_cons D.inside)
      val whole = whole_case (cases_for about_inside) branch law (#law law) []
    in prove_law about_inside longer_list outer_sets (fn (sets, hyps) => fn inner =>
         let
           val [chain, chain_m, all_inside, laws_m] = hyps
           val (values_m, laws_m') = parts_of_laws xm laws_m
           val chain = hd (shorter_chains sets [("z", (longer_list, xp))] [chain])
           val inside_parts = cut (outer_sets @ [all_inside]) (values split_itself [vd, vl, vm])
           val (d_in_m, l_in_m) = (and_left inside_parts, and_right inside_parts)
           val given_3 = program_gives sets (xm, xp) (v "z3") values_m (by sets (Set (v "z3")), chain_m)
         in with_value "z1" sets (xm, with_d xp) values_m (fn _ => fn [set_1, chain_1, given_1] => fn _ => with_value "z2" sets (xm, xd) values_m (fn _ => fn [set_2, chain_2, given_2] => fn _ =>
              let
                val sets = set_1 :: set_2 :: sets
                val known = [chain, chain_m, chain_1, chain_2, d_in_m, l_in_m, laws_m]
                val before_it = use_law_at about_inside xl before_found (sets, known) inside_l
                val from_m = List.map (fn (about, _, l, found) => use_law_at about l found (sets, known) (law_named about laws_m')) calls_m
              in fill (split_families sets yv inner @ before_it :: from_m @ [given_1, given_2, given_3] @ sets) (law_size law) (values whole (List.map v vars @ [sv, yv])) end
              | _ => raise Fail "cons_inside") | _ => raise Fail "cons_inside") end) end
  val values_longer = cut (outer_sets @ [values_l]) (values values_cons [vd, vl])
  (* d, l *)
  val laws_cons = close ["d", "l"] (given [Set vd, Set vl, list_laws xl]
    (is (list_laws longer_list) (and_intro (is (first_laws longer_list) (join (values_longer :: cons_four @ [cons_occurs]))) cons_inside)))

  (* ==== the programs for one step ====
     For each rule that has a program: the formulas whose program is used, the calls, the values that are computed, the families, the facts
     that are needed beside those of the program, and the result: the sequent (l, p) and the name of the value (l => p) *)
  type step_law = {law : law, number : int, formulas : pattern list, calls : (about * pattern * pattern * (string * pattern) list) list,
    computed : (string * (pattern * pattern)) list, moving : (which * pattern) list, more : (pattern * pattern * string) list, result : pattern * pattern, value : string}
  fun rule_of_step k = List.nth (R.stage01_rules, k) : rule
  (* more: the sequents (l, p) of the premises, with the name of the value (l => p) *)
  fun step_law_for (k, formulas, calls, computed, moving, more, value) : step_law =
    let
      val {commands, env, needs, name, ...} : part = #2 (valOf (List.find (fn (j, _) => j = k) D.new_steps))
      val {variables, result, ...} = rule_of_step k
      val sequent = case result of C (8, D (l, p)) => (l, p) | _ => raise Fail "step_law_for"
      val zs = distinct (value :: List.map #1 computed @ List.map (fn (_, _, z) => z) more @ List.concat (List.map (fn (about, _, l, found) =>
        List.map (fn (z, _) => case put_known found (X z) of X y => y | _ => raise Fail "step_law_for") (#values_of about l)) calls))
      val law = law_with_formulas formulas (coded (D.part_program (#2 (valOf (List.find (fn (j, _) => j = k) D.new_steps)))), "ds" :: variables @ zs, env,
        needs @ List.map (fn (_, _, z) => Stage00Rules.is_theorem (X z)) more, moving, List.map (fn (z, lp) => gives_value lp (v z)) computed, [Stage00Rules.is_theorem (X value)]) calls commands
    in {law = law, number = k, formulas = formulas, calls = calls, computed = computed, moving = moving, more = more, result = sequent, value = value} end
  fun lift_step (k, formulas) =
    let val p = case #result (rule_of_step k) of C (8, D (_, p)) => p | _ => raise Fail "lift_step"
    in step_law_for (k, formulas, [(about_lift, K (v D.lift_all_name), xl, [("p", p)])], [], formulas_of xl, [], "z") end
  val e_all = Tr.all (xi, xp)
  val step_laws =
    [lift_step (30, []), lift_step (31, []), lift_step (32, []), lift_step (33, [xp, xq]), lift_step (34, [xp]),
     step_law_for (35, [], [(about_occurs, K (v D.occurs_name), xl, [("a", xp)])], [], formulas_of xl, [], "z"),
     step_law_for (36, [xp], [(about_compose, K (v D.compose_all_name), xl, [("a", Tr.to (xp, xq)), ("b", xp), ("c", xq)]),
         (about_form, K (v D.form_name), xl, [("z", x2)]), (about_form, K (v D.form_name), xl, [("p", xq), ("z", x3)])],
       [("z1", (xl, Tr.to (xp, xq))), ("z2", (xl, xp)), ("z3", (xl, xq))], formulas_of xl, [(xl, Tr.to (xp, xq), "z1"), (xl, xp, "z2")], "z3"),
     step_law_for (37, [xp], [(about_general, K (v D.general_all_name), xl, [("a", xp), ("b", e_all)]), (about_form, K (v D.form_name), xl, [("p", e_all), ("z", x2)])],
       [("z1", (xl, xp)), ("z2", (xl, e_all))], [(Formulas_of, xl), (Not_free_in, xl)], [(xl, xp, "z1")], "z2"),
     step_law_for (38, [], [], [], [], [(cons (xp, xl), xq, "z")], "z"),
     step_law_for (39, [xp], [(about_inside, K (v D.inside_name), xl, [])], [], [(Formulas_of, xl), (Formulas_of, xm)], [(xl, xp, "z")], "z3"),
     lift_step (40, [xp])]

  (* ==== what is known for each fact in the list L of what a correct proof in Stage01 proves ====
     prop n ps L: for the fact with the number n and the parts ps. It says that the program for formulas works, and that the laws for lists hold *)
  val any_list = "tr.l0"
  (* the bound variables get names that no rule has, so any pattern of a rule can be put in *)
  val rule_variables = distinct (List.concat (List.map #variables R.stage01_rules) @ ["d", "l", "m"])
  val laws_template = Q.with_new_names (tuple (List.map v rule_variables)) (list_laws (X any_list))
  fun laws_of l = substitute (value l, any_list, laws_template)
  val laws_for_longer = is (every ["d", "l"] (chain [Set vd, Set vl, laws_of xl] (laws_of longer_list))) laws_cons
  fun good_list l L = [laws_of l, all_in as_formula (value l, L)]
  fun not_free_for i : family = {f = fn e => Ordered (number 1, Ordered (i, e)), vars = []}
  fun prop n ps L =
    case (n, ps) of
      (0, [p]) => [works p] | (1, [_, p]) => [works p] | (2, [_, _, p]) => [works p] | (3, [_, _, _, q]) => [works q] | (9, [p]) => [works p]
    | (4, [l]) => good_list l L
    | (5, [p, l]) => good_list l L @ [occ (value p, value l)]
    | (6, [i, l]) => [all_in (not_free_for (value i)) (value l, L)]
    | (7, [l, m]) => good_list m L @ [all_in itself (value l, value m)]
    | (8, [l, p]) => good_list l L @ [works p]
    | _ => raise Fail "prop"
  val part_counts = [1, 2, 3, 4, 1, 2, 2, 2, 2, 1]
  fun numbered prefix count = List.tabulate (count, fn i => prefix ^ Int.toString i)
  fun fact_term n xs = value (C (n, Tr.tuple (List.map X xs)))
  fun all_good n L =
    let val xs = numbered "tr.v." (List.nth (part_counts, n))
    in every xs (chain (List.map (Set o v) xs @ [occ (fact_term n xs, L)]) (conj (prop n (List.map X xs) L))) end
  fun numbers_differ (m, n) =
    if m < n then less (m, n) else let val e = Equal (number m, number n) in discharge e (by [less (n, m), turn (assume e)] False) end
  (* ext: extends (L, L'). From prop n ps L to prop n ps L' *)
  fun grown (L, L') ext n ps sets ths =
    ListPair.mapEq (fn (th, (old, new)) =>
        if old = new then is new th
        else case (n, ps) of
            (6, [i, l]) => is new (cut [set_of_value sets i, is old th, ext] (values moves_free [value i, value l, L, L']))
          | (_, _) => let val l = case (n, ps) of (4, [l]) => l | (5, [_, l]) => l | (7, [_, m]) => m | (8, [l, _]) => l | _ => raise Fail "grown"
                      in is new (cut [is old th, ext] (values moves_formula [value l, L, L'])) end)
      (ths, ListPair.zipEq (prop n ps L, prop n ps L'))
  (* the list L gets one more fact r. third: what is known if a fact with the number n is r *)
  val r0 = v "tr.r" and L0 = v "tr.l"
  fun good_longer n known (r, L) L_good third =
    let
      val xs = numbered "tr.v." (List.nth (part_counts, n))
      val ps = List.map X xs
      val sets = List.map (assume o Set o v) xs
      val L' = Cons (r, L)
      val fact = fact_term n xs
      val fact_set = set_of_value sets (C (n, Tr.tuple ps))
      val h = occ (fact, L')
      val e = Equal (fact, r)
      val goal = conj (prop n ps L')
      val either = cut [fact_set, by known (Set r), by known (Set L), assume h] (values Lists_.in_cons [fact, r, L])
      val ext = cut [by known (Set r), by known (Set L)] (values extends_cons [r, L])
      val first = discharge e (is goal (third (xs, ps, sets, ext) (assume e)))
      val h' = occ (fact, L)
      val before_it = cut (sets @ [assume h']) (values L_good (List.map v xs))
      val later = discharge h' (is goal (join (grown (L, L') ext n ps sets (split before_it (List.length (prop n ps L))))))
    in is (all_good n L') (close xs (given (List.map (Set o v) xs @ [h]) (by [either, first, later] goal))) end
  val number_v = v "tr.k"
  (* k, r, L: the fact (k, r) has another number than n *)
  fun good_other n =
    let
      val hyps = [Set number_v, Set r0, Set L0, Not (Equal (number n, number_v)), all_good n L0]
      val known = List.map assume hyps
      val r = Ordered (number_v, r0)
      val here = by [pair_set (number_v, r0), hd known, List.nth (known, 1)] (Set r) :: known
      val th = good_longer n here (r, L0) (List.last known) (fn (xs, ps, sets, _) => fn e =>
        let val parts_set = set_of_value sets (Tr.tuple ps)
        in by [by (pair_parts (number n, value (Tr.tuple ps)) (number_v, r0) :: number_set n :: parts_set :: e :: here) False] (conj (prop n ps (Cons (r, L0)))) end)
    in close ["tr.k", "tr.r", "tr.l"] (given hyps th) end
  (* the parts, L: the new fact has the number n, and prop holds for its parts *)
  fun good_same n =
    let
      val ws = numbered "tr.w." (List.nth (part_counts, n))
      val qs = List.map X ws
      val r = fact_term n ws
      val hyps = List.map (Set o v) ws @ [Set L0, all_good n L0] @ prop n qs L0
      val known = List.map assume hyps
      val w_sets = List.take (known, List.length ws)
      val rest = List.drop (known, List.length ws)
      val here = set_of_value w_sets (C (n, Tr.tuple qs)) :: known
      val th = good_longer n here (r, L0) (List.nth (rest, 1)) (fn (xs, ps, sets, ext) => fn e =>
        let
          val (vts, ts) = (List.map v xs, List.map v ws)
          val both = by (pair_parts (number n, value (Tr.tuple ps)) (number n, value (Tr.tuple qs)) :: number_set n :: e ::
            [set_of_value sets (Tr.tuple ps), set_of_value w_sets (Tr.tuple qs)]) (Equal (value (Tr.tuple ps), value (Tr.tuple qs)))
          val equal = List.map (fn (x, t) => by (both :: tuple_parts vts ts @ tuple_sets vts @ tuple_sets ts @ sets @ w_sets) (Equal (x, t))) (ListPair.zipEq (vts, ts))
          val new = join (grown (L0, Cons (r, L0)) ext n qs w_sets (List.drop (rest, 2)))
        in Q.replace (List.map turn equal) new (conj (prop n ps (Cons (r, L0)))) end)
    in close (ws @ ["tr.l"]) (given hyps th) end
  val ten = List.tabulate (10, fn n => n)
  val goods_other = List.map good_other ten
  val goods_same = List.map good_same ten

  (* ==== the translation, for the list L of what is proved in Stage01 and the list y of what is proved in Stage00 ====
     kept n: the facts with the number n are in y too. chained: for each sequent (l, p) of L, (l => p) is a theorem of y *)
  val copied_facts = [0, 1, 2, 3, 9]
  val tx = v "tr.x"
  val [vt0, vt1, vt2] = List.map v ["tr.v.0", "tr.v.1", "tr.v.2"]
  fun with_fact n t = Ordered (number n, t)
  fun kept n (L, y) = Forall ("tr.x", Implies (Set tx, Implies (occ (with_fact n tx, L), occ (with_fact n tx, y))))
  fun proved_chains (l, p) y = Forall ("tr.v.2", Implies (Set vt2, Implies (is_chain (l, p, vt2), occ (with_fact Stage00Rules.theorem vt2, y))))
  fun chained (L, y) = every ["tr.v.0", "tr.v.1"] (chain [Set vt0, Set vt1, occ (with_fact 8 (Ordered (vt0, vt1)), L)] (proved_chains (vt0, vt1) y))
  val [y1v, y2v] = List.map v ["tr.y1'", "tr.y2'"]
  val L_vars = ["tr.l", "tr.y1'", "tr.y2'"]
  fun fact_is_set n t t_set = by [pair_set (number n, t), number_set n, t_set] (Set (with_fact n t))
  (* t is r or it is in L *)
  fun new_or_old (t, r) (t_set, r_set, l_set) h = cut [t_set, r_set, l_set, h] (values Lists_.in_cons [t, r, L0])
  fun parts_equal (n, s) (m, t) e s_set t_set = by [pair_parts (number n, s) (number m, t), number_set n, number_set m, e, s_set, t_set] (Equal (s, t))
  (* from the lists L and y1 to longer ones. r: the new fact in L. third: from an equation with it *)
  fun kept_step n (r, r_set, l_set) (before_it, ext) third =
    let
      val t = with_fact n tx
      val t_set = fact_is_set n tx (assume (Set tx))
      val h = occ (t, Cons (r, L0))
      val goal = occ (t, y2v)
      val e = Equal (t, r)
      val first = discharge e (is goal (third (assume (Set tx)) (assume e)))
      val h' = occ (t, L0)
      val later = discharge h' (moved ext t t_set (cut [assume (Set tx), assume h'] (values before_it [tx])))
    in is (kept n (Cons (r, L0), y2v)) (close ["tr.x"] (given [Set tx, h] (by [new_or_old (t, r) (t_set, r_set, l_set) (assume h), first, later] goal))) end
  fun chained_step (r, r_set, l_set) (before_it, ext) third =
    let
      val t = with_fact 8 (Ordered (vt0, vt1))
      val sets = List.map (assume o Set) [vt0, vt1]
      val pair = by (pair_set (vt0, vt1) :: sets) (Set (Ordered (vt0, vt1)))
      val t_set = fact_is_set 8 (Ordered (vt0, vt1)) pair
      val h = occ (t, Cons (r, L0))
      val goal = proved_chains (vt0, vt1) y2v
      val e = Equal (t, r)
      val first = discharge e (is goal (third (pair, sets) (assume e)))
      val h' = occ (t, L0)
      val z_set = assume (Set vt2)
      val hyps = [Set vt2, is_chain (vt0, vt1, vt2)]
      val later = discharge h' (is goal (close ["tr.v.2"] (given hyps (moved ext (with_fact Stage00Rules.theorem vt2) (fact_is_set Stage00Rules.theorem vt2 z_set)
        (cut (List.map assume hyps) (values (is (proved_chains (vt0, vt1) y1v) (cut (sets @ [assume h']) (values before_it [vt0, vt1]))) [vt2]))))))
    in is (chained (Cons (r, L0), y2v)) (close ["tr.v.0", "tr.v.1"] (given [Set vt0, Set vt1, h] (by [new_or_old (t, r) (t_set, r_set, l_set) (assume h), first, later] goal))) end
  (* k, r, L, y1, y2: the new fact (k, r) has another number *)
  fun other_number n old step new =
    let
      val hyps = [Set number_v, Set r0, Set L0, Not (Equal (number n, number_v)), extends (y1v, y2v), old]
      val known = List.map assume hyps
      val r = Ordered (number_v, r0)
      val r_set = by (pair_set (number_v, r0) :: known) (Set r)
      fun third t t_set e goal = by [by [pair_parts (number n, t) (number_v, r0), number_set n, t_set, e, hd known, List.nth (known, 1), List.nth (known, 3)] False] goal
    in close (["tr.k", "tr.r"] @ L_vars) (given hyps (is (new r) (step (r, r_set, List.nth (known, 2)) (List.nth (known, 5), List.nth (known, 4)) third))) end
  val kept_other = List.map (fn n => (n, other_number n (kept n (L0, y1v)) (fn r => fn before_it => fn third =>
    kept_step n r before_it (fn t_set => fn e => third tx t_set e (occ (with_fact n tx, y2v)))) (fn r => kept n (Cons (r, L0), y2v)))) copied_facts
  val chained_other = other_number 8 (chained (L0, y1v)) (fn r => fn before_it => fn third =>
    chained_step r before_it (fn (pair, _) => fn e => third (Ordered (vt0, vt1)) pair e (proved_chains (vt0, vt1) y2v))) (fn r => chained (Cons (r, L0), y2v))
  (* r, L, y1, y2 *)
  val kept_same = List.map (fn n =>
    let
      val r = with_fact n r0
      val hyps = [Set r0, Set L0, extends (y1v, y2v), kept n (L0, y1v), occ (r, y2v)]
      val known = List.map assume hyps
      val th = kept_step n (r, fact_is_set n r0 (hd known), List.nth (known, 1)) (List.nth (known, 3), List.nth (known, 2)) (fn t_set => fn e =>
        Q.replace [turn (parts_equal (n, tx) (n, r0) e t_set (hd known))] (List.last known) (occ (with_fact n tx, y2v)))
    in (n, close ("tr.r" :: L_vars) (given hyps th)) end) copied_facts
  (* l, p, L, y1, y2 *)
  val chained_same =
    let
      val (l0, p0) = (v "tr.w.0", v "tr.w.1")
      val r = with_fact 8 (Ordered (l0, p0))
      val hyps = [Set l0, Set p0, Set L0, extends (y1v, y2v), chained (L0, y1v), proved_chains (l0, p0) y2v]
      val known = List.map assume hyps
      val pair0 = by (pair_set (l0, p0) :: known) (Set (Ordered (l0, p0)))
      val th = chained_step (r, fact_is_set 8 (Ordered (l0, p0)) pair0, List.nth (known, 2)) (List.nth (known, 4), List.nth (known, 3)) (fn (pair, sets) => fn e =>
        let val both = by (pair_parts (vt0, vt1) (l0, p0) :: parts_equal (8, Ordered (vt0, vt1)) (8, Ordered (l0, p0)) e pair pair0 :: sets @ known) (And (Equal (vt0, l0), Equal (vt1, p0)))
        in Q.replace [turn (and_left both), turn (and_right both)] (List.last known) (proved_chains (vt0, vt1) y2v) end)
    in close (["tr.w.0", "tr.w.1"] @ L_vars) (given hyps th) end
  (* what holds for the formulas of l in L, holds in y too. vars, l, L, y *)
  fun carry_law (family as {f, vars} : family) (n, part) =
    let
      val hyps = List.map (Set o v) vars @ [all_in family (vl, L0), kept n (L0, y1v)]
      val known = List.map assume hyps
      val here = [Set te, occ (te, vl)]
      val hs = List.map assume here
      val [in_l, all_kept] = List.drop (known, List.length vars)
      val part_set = by (pair_set (v "i", te) :: hd hs :: known) (Set (part te))
      val th = cut [part_set, cut hs (values in_l [te])] (values all_kept [part te])
    in close (vars @ ["l", "tr.l", "tr.y1'"]) (given hyps (is (all_in family (vl, y1v)) (generalisation "tr.e" (given here th)))) end
  val carry_formula = carry_law as_formula (0, fn e => e)
  val carry_free = carry_law as_not_free (1, fn e => Ordered (v "i", e))
  (* vars, d, l, y: the other direction of split_law *)
  fun join_law (family as {f, vars} : family) =
    let
      val hyps = List.map (Set o v) vars @ [Set vd, Set vl, occ (f vd, yv), all_in family (vl, yv)]
      val known = List.map assume hyps
      val [d_set, l_set, first, rest] = List.drop (known, List.length vars)
      val h = occ (te, cons_v (vd, vl))
      val either = cut [assume (Set te), d_set, l_set, assume h] (values Lists_.in_cons [te, vd, vl])
      val e = Equal (te, vd)
      val one = discharge e (Q.replace [turn (assume e)] first (occ (f te, yv)))
      val two = use (assume (Set te)) (values rest [te])
    in close (vars @ ["d", "l", "tr.y"]) (given hyps (is (all_in family (cons_v (vd, vl), yv)) (generalisation "tr.e" (given [Set te, h] (by [either, one, two] (occ (f te, yv))))))) end
  val [join_formula, join_free, join_itself] = List.map join_law [as_formula, as_not_free, itself]
  (* nothing is in the empty list. t: a set *)
  fun not_there (t, t_set) goal = let val h = occ (t, Nil) in discharge h (by [cut [t_set] (values Lists_.not_in_nil [t]), assume h] goal) end
  fun none_in (family as {f, ...} : family) y = is (all_in family (nil_v, y)) (generalisation "tr.e" (discharge (Set te) (not_there (te, assume (Set te)) (occ (f te, y)))))

  (* ==== one step of a proof in Stage01 ==== *)
  fun parts_of_pattern 1 a = [a] | parts_of_pattern i (D (a, b)) = a :: parts_of_pattern (i - 1) b | parts_of_pattern _ _ = raise Fail "parts_of_pattern"
  fun parts_of_fact (C (n, a)) = if n < 10 then (n, parts_of_pattern (List.nth (part_counts, n)) a) else raise Fail "parts_of_fact" | parts_of_fact _ = raise Fail "parts_of_fact"
  fun find_fact known p = case List.find (fn h => statement h = p) known of SOME h => h | NONE => raise Fail "DeductionCorrect: a fact is not there"
  (* the program for formulas works for p, if it does for the variables in p that are formulas *)
  fun works_of sets known p =
    case p of
      X _ => find_fact known (works p)
    | C (0, _) => is (works p) works_bottom
    | C (3, D (a, b)) => is (works p) (cut (List.map (set_of_value sets) [a, b]) (values works_member [value a, value b]))
    | C (2, D (a, b)) => is (works p) (cut (List.map (set_of_value sets) [a, b] @ List.map (works_of sets known) [a, b]) (values works_to [value a, value b]))
    | C (4, D (i, a)) => is (works p) (cut (List.map (set_of_value sets) [i, a] @ [works_of sets known a]) (values works_all [value i, value a]))
    | _ => raise Fail "works_of"
  (* what is known about the premises. goods: all_good n for each n *)
  type premises = {sets : theorem list, goods : theorem list, premises : (pattern * theorem) list, l_set : theorem}
  fun prop_of ({sets, goods, ...} : premises) (a, there) =
    let val (n, ps) = parts_of_fact a
        val th = cut (List.map (set_of_value sets) ps @ [there]) (values (List.nth (goods, n)) (List.map value ps))
        val props = prop n ps cl
    in ListPair.mapEq (fn (p, th) => is p th) (props, split th (List.length props)) end
  (* the theorems of prop for the new fact of the rule k *)
  fun new_prop k (here as {sets, premises, l_set, ...} : premises) (known : theorem list) =
    let
      val (n, ps) = parts_of_fact (#result (rule_of_step k))
      fun premise p = #2 (valOf (List.find (fn (q, _) => p = q) premises))
      fun set p = set_of_value sets p
      fun good_of l = List.map (find_fact known) (good_list l cl)
      fun longer_good (p, l) =
        let val [laws, formulas] = good_of l
        in [is (laws_of (cons (p, l))) (cut [set p, set l, laws] (values laws_for_longer [value p, value l])),
            cut [set p, set l, is (occ (with_fact 0 (value p), cl)) (premise (Tr.is_formula p)), formulas] (values join_formula [value p, value l, cl])] end
      val nothing_good = [is (laws_of nil_pattern) laws_nil, none_in as_formula cl]
    in case (n, ps) of
        (4, [C (5, _)]) => nothing_good
      | (4, [C (6, D (p, l))]) => longer_good (p, l)
      | (5, [p, list as C (6, D (q, l))]) => longer_good (q, l) @ [is (occ (value p, value list)) (
          if p = q then Lists_.first_in [set p, set l] (value p, value l)
          else cut [find_fact known (occ (value p, value l))] (by (Lists_.later_in [set p, set q, set l] (value p, value q, value l) :: [set p, set q, set l])
            (Implies (occ (value p, value l), occ (value p, Cons (value q, value l))))))]
      | (6, [_, C (5, _)]) => [none_in as_not_free cl]
      | (6, [i, C (6, D (p, l))]) => [cut [set i, set p, set l, premise (Tr.fact R.not_free [i, p]), find_fact known (all_in (not_free_for (value i)) (value l, cl))]
          (values join_free [value i, value p, value l, cl])]
      | (7, [C (5, _), m]) => good_of m @ [none_in itself (value m)]
      | (7, [C (6, D (p, l)), m]) => good_of m @ [cut [set p, set l, find_fact known (occ (value p, value m)), find_fact known (all_in itself (value l, value m))]
          (values join_itself [value p, value l, value m])]
      | (8, [l, p]) => good_of l @ [works_of sets known p]
      | _ => [works_of sets known (List.last ps)] end

  (* what a translation of the steps s is, if they prove L *)
  fun translation_parts (s, L) (s1, y1) = [Set s1, Set y1, correct (s1, y1), gives (loop, Ordered (loop, s), s1)] @ List.map (fn n => kept n (L, y1)) copied_facts @ [chained (L, y1)]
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
  fun step_body ts = case ts of [s, L] => And (translated (s, L), conj (List.map (fn n => all_good n L) ten)) | _ => raise Fail "step_body"

  val tested = List.map #1 D.new_steps @ List.map #1 D.moved_axioms @ D.dropped_rules
  fun test_digits k = List.mapPartial (fn j => if j = k then NONE else SOME (digits_differ (k, j))) tested
  (* the first laws of the list l, a variable, and the last one *)
  fun first_of known l = is (first_laws l) (and_left (find_fact known (laws_of l)))
  fun last_of known l = is (law_at about_inside l) (and_right (find_fact known (laws_of l)))
  (* The program for a rule, after the steps s1, which prove y1. known: what prop says about the premises, and the new fact.
     proof (s2, y2) ths z only: ths as in open_result, z is the value for the new sequent, and only says that no other set is this value *)
  fun run_new ({law, formulas, calls, computed, moving, more, result, value = z_name, number} : step_law) ({sets, premises, l_set, ...} : premises) known
      (s1, y1) (basic, kept_all, all_chained) goal_is proof =
    let
      val {variables, ...} = rule_of_step number
      fun set p = set_of_value sets p
      val wanted = (z_name, result) :: computed @
        List.concat (List.map (fn (about, _, l, found) => List.map (fn (z, (l, x)) => (case put_known found (X z) of X z => z | _ => raise Fail "run_new", (l, put_known found x))) (#values_of about l)) calls) @
        List.map (fn (l, p, z) => (z, (l, p))) more
      val wanted = List.foldl (fn ((z, lp), found) => if List.exists (fn (y, _) => y = z) found then found else found @ [(z, lp)]) [] wanted
      (* the values exist *)
      fun open_values [] z_sets facts only = body z_sets facts (valOf only)
        | open_values ((z, (l, p)) :: rest) z_sets facts only =
            with_value z sets (l, p) (#1 (parts_of_laws l (first_of known l))) (fn _ => fn ths => fn only' =>
              open_values rest (hd ths :: z_sets) (tl ths @ facts) (if z = z_name then SOME only' else only))
      and body z_sets facts only =
        let
          val all_sets = z_sets @ sets
          fun copied (n, t) t_set there = cut [t_set, is (occ (with_fact n t, cl)) there] (values (#2 (valOf (List.find (fn (m, _) => m = n) kept_all))) [t])
          val in_y1 = List.mapPartial (fn (C (n, a), there) => if List.exists (fn m => m = n) copied_facts then SOME (copied (n, value a) (set a) there) else NONE | _ => NONE) premises
          val families = List.map (fn (which, l) =>
            let val before_it = case which of Formulas_of => find_fact known (all_in as_formula (value l, cl)) | Not_free_in => find_fact known (all_in as_not_free (value l, cl))
                fun kept_n n = #2 (valOf (List.find (fn (m, _) => m = n) kept_all))
            in case which of
                Formulas_of => cut [before_it, kept_n 0] (values carry_formula [value l, cl, y1])
              | Not_free_in => cut [set xi, before_it, kept_n 1] (values carry_free [v "i", value l, cl, y1]) end) moving
          (* the rule for an assumption p of the list: p is a formula *)
          val assumption = if number <> 35 then [] else [cut [set xp, find_fact known (occ (v "p", vl))] (values (hd families) [v "p"])]
          fun theorem_of (l, p, z) =
            let
              val there = #2 (valOf (List.find (fn (q, _) => q = C (8, D (l, p))) premises))
              val z_set = by z_sets (Set (v z))
              val chain = case l of
                  C (6, D (d, l)) => cut [set d, set l, set p, z_set, find_fact facts (is_chain (value l, value (Tr.to (d, p)), v z))] (values cons_there [value d, value l, value p, v z])
                | _ => find_fact facts (is_chain (value l, value p, v z))
              val all = is (proved_chains (value l, value p) y1) (cut [set l, set p, there] (values all_chained [value l, value p]))
            in cut [z_set, chain] (values all [v z]) end
          val theorems = List.map theorem_of more
          val lists = if number = 39 then [xl, xm] else [xl]
          val calls_known = List.map (first_of known) (if List.null calls then [] else lists) @ facts @ known
          val laws = List.map (fn (about, _, l, found) => use_law_at about l found (all_sets, calls_known)
            (if #name about = #name about_inside then last_of known l else law_named about (#2 (parts_of_laws l (first_of known l))))) calls
          val works_here = List.map (works_of sets known) formulas
          val {vars, f = _, env, needs, extra, makes, ...} = law
          val name = D.step_name number
          val spec = {vars = vars, f = v name, env = env, needs = needs, extra = extra, makes = makes}
          val ts = List.map (fn x => if x = "ds" then Tr.digits_term number else v x) vars
          val th = values (assume (law_formula spec)) (ts @ [s1, y1])
          val th = fill (digits_set number :: basic @ in_y1 @ families @ assumption @ theorems @ facts @ laws @ works_here @ all_sets) (law_size law) th
          val all = (v name, Ordered (Tr.digits_term number, value (Tr.tuple (List.map X variables))), s1, y1, List.map value makes)
        in open_result all (is (result_formula all) th) (fn s2y2 => fn ths => is goal_is (proof s2y2 ths (v z_name, only))) end
    in open_values wanted [] [] NONE end

  (* the rule k, for the longer proof *)
  fun deduction_step k known =
    let
      val here = clause_known R.stage01_rules k known
      val {sets, s_set, l_set, differ, premises} = here
      val {step_set, r_set, s_new, l_new} = longer_sets R.stage01_rules k here
      val {step, result, rule} = clause_parts R.stage01_rules k
      val (longer_s, longer_l) = (Cons (step, cs), Cons (result, cl))
      val before_it = from_tuple step_body [cs, cl] (s_set :: l_set :: known)
      val translated_before = is (translated (cs, cl)) (and_left before_it)
      val goods = ListPair.mapEq (fn (n, th) => is (all_good n cl) th) (ten, split (and_right before_it) 10)
      val premises_here : premises = {sets = sets, goods = goods, premises = premises, l_set = l_set}
      val props = List.concat (List.map (prop_of premises_here) premises)
      (* an assumption of a list is a formula in it *)
      val props = if k <> 35 then props else
        let val in_l = cut [by sets (Set (v "p")), find_fact props (occ (v "p", vl))] (values (find_fact props (all_in as_formula (vl, cl))) [v "p"])
        in is (works xp) (hd (prop_of premises_here (Tr.is_formula xp, in_l))) :: props end
      val news = new_prop k premises_here props
      val (n, ps) = parts_of_fact (#result rule)
      val (arg, arg_set) = (value (Tr.tuple ps), set_of_value sets (Tr.tuple ps))
      val part_sets = List.map (set_of_value sets) ps
      val goods_new = List.map (fn m =>
        is (all_good m longer_l) (if m = n then cut (part_sets @ [l_set, List.nth (goods, m)] @ news) (values (List.nth (goods_same, m)) (List.map value ps @ [cl]))
        else cut [number_set n, arg_set, l_set, numbers_differ (m, n), List.nth (goods, m)] (values (List.nth (goods_other, m)) [number n, arg, cl]))) ten
      val one = Pair_tree (Set_tree (Tr.digits_term k), env_tree (Tr.tuple (List.map X (#variables rule))))
      val steps = cons_tree (one, Set_tree cs)
      val base = s_set :: step_set :: sets @ digits_sets @ test_digits k
      val new_translation = open_translation (cs, cl) translated_before (fn (s1, y1) => fn ths =>
        let
          val s1_set :: y1_set :: right :: run_rest :: rest = ths
          val kept_all = ListPair.zipEq (copied_facts, List.take (rest, 5))
          val all_chained = List.nth (rest, 5)
          (* the translation is now s2 and proves y2. ext: y1 is in y2. new: what is proved about the new fact, if it is of a kind that is kept *)
          fun finish (s2, y2) (s2_set, y2_set, right2, ext) inner new =
            let
              val known = s1_set :: s2_set :: base
              val (_, th) = run_program {known = known @ program_sets, unfold = fn _ => fn _ => fn _ => (Set_tree s2, inner ())} (List.map (Any o v) program_names) D.step_named (Pair_tree (one, Set_tree s1))
              val run_step = is (gives (step_v, Ordered (step, s1), s2)) (cut [th] (values (assume does_step) [Ordered (step, s1), s2]))
              val run = runs_loop known (s1, run_rest) steps (s2, run_step)
              fun other m th = cut [number_set n, arg_set, l_set, numbers_differ (m, n), ext, th]
              val kept_new = List.map (fn (m, th) => if m = n then cut [arg_set, l_set, ext, th, new ()] (values (#2 (valOf (List.find (fn (j, _) => j = m) kept_same))) [arg, cl, y1, y2])
                else other m th (values (#2 (valOf (List.find (fn (j, _) => j = m) kept_other))) [number n, arg, cl, y1, y2])) kept_all
              val chained_new = if n = 8 then cut (part_sets @ [l_set, ext, all_chained, new ()]) (values chained_same (List.map value ps @ [cl, y1, y2]))
                else other 8 all_chained (values chained_other [number n, arg, cl, y1, y2])
            in has_translation (longer_s, longer_l) (s2, y2) ([s2_set, y2_set, right2, is (gives (loop, Ordered (loop, longer_s), s2)) run] @ kept_new @ [chained_new]) end
          fun nothing () = raise Fail "deduction_step"
        in
          case List.find (fn {number, ...} : step_law => number = k) step_laws of
            SOME law => run_new law premises_here props (s1, y1) ([s1_set, y1_set, right], kept_all, all_chained) (translated (longer_s, longer_l)) (fn (s2, y2) => fn ths => fn (z, only) =>
              case ths of
                s2_set :: y2_set :: right2 :: run :: ext :: made :: _ =>
                  let
                    val [l, p] = ps
                    (* each value for the new sequent is z *)
                    fun new () = is (proved_chains (value l, value p) y2) (close ["tr.v.2"] (given [Set vt2, is_chain (value l, value p, vt2)]
                      (Q.replace [turn (cut [assume (Set vt2), assume (is_chain (value l, value p, vt2))] (values only [vt2]))] made (occ (with_fact Stage00Rules.theorem vt2, y2)))))
                  in finish (s2, y2) (s2_set, y2_set, right2, ext) (fn () => run) new end
              | _ => raise Fail "deduction_step")
          | NONE =>
              if List.exists (fn j => j = k) D.dropped_rules then finish (s1, y1) (s1_set, y1_set, right, values extends_itself [y1]) nothing nothing
              else
                let
                  val k' = case List.find (fn (j, _) => j = k) D.moved_axioms of SOME (_, j) => j | NONE => k
                  val step' = Ordered (Tr.digits_term k', value (Tr.tuple (List.map X (#variables rule))))
                  fun in_y1 (C (m, a), there) = cut [set_of_value sets a, is (occ (with_fact m (value a), cl)) there] (values (#2 (valOf (List.find (fn (j, _) => j = m) kept_all))) [value a])
                    | in_y1 _ = raise Fail "in_y1"
                  val law = cut (sets @ [s1_set, y1_set] @ differ @ List.map in_y1 premises @ [right]) (values (step_law k') (List.map v (#variables rule) @ [s1, y1]))
                in case split law 5 of
                     [s2_set, y2_set, right2, ext, there] => finish (Cons (step', s1), Cons (result, y1)) (s2_set, y2_set, right2, ext) nothing (fn () => there)
                   | _ => raise Fail "deduction_step" end
        end)
    in to_tuple step_body [longer_s, longer_l] [s_new, l_new] (and_intro new_translation (join goods_new)) end

  (* ==== the whole program ==== *)
  val no_steps_law =
    let
      val (_, th) = run_program {known = program_sets, unfold = no_unfold} [Any loop, Any step_v] loop_named (Pair_tree (Program (Any loop), nil_tree))
      val run = cut [th] (values (assume does_loop) [Ordered (loop, Nil), Nil])
      val nil_set = code_set 5 []
      val right = by [List.nth (#closed target, 0), by [pair_set (Nil, Nil), nil_set] (Set (Ordered (Nil, Nil)))] (correct (Nil, Nil))
      fun nothing_kept n = close ["tr.x"] (discharge (Set tx) (not_there (with_fact n tx, fact_is_set n tx (assume (Set tx))) (occ (with_fact n tx, Nil))))
      val nothing_chained =
        let val sets = [Set vt0, Set vt1]
            val pair = by (pair_set (vt0, vt1) :: List.map assume sets) (Set (Ordered (vt0, vt1)))
        in close ["tr.v.0", "tr.v.1"] (given sets (not_there (with_fact 8 (Ordered (vt0, vt1)), fact_is_set 8 (Ordered (vt0, vt1)) pair) (proved_chains (vt0, vt1) Nil))) end
      fun nothing_good n =
        let val xs = numbered "tr.v." (List.nth (part_counts, n))
            val sets = List.map (Set o v) xs
        in is (all_good n Nil) (close xs (given sets (not_there (fact_term n xs, set_of_value (List.map assume sets) (C (n, Tr.tuple (List.map X xs)))) (conj (prop n (List.map X xs) Nil))))) end
      val th = and_intro (has_translation (Nil, Nil) (Nil, Nil) ([nil_set, nil_set, right, run] @ List.map nothing_kept copied_facts @ [nothing_chained])) (join (List.map nothing_good ten))
    in to_tuple step_body [Nil, Nil] [nil_set] th end
  val every_step = over_tuples [sv, yv] source step_body ((fn _ => no_steps_law) :: List.tabulate (List.length R.stage01_rules, deduction_step))

  (* what is proved about the program, for the steps all_s, which prove all_l: for each sequent (l, p) in all_l there is a z that is (l => p) and
     is a theorem of the new proof *)
  val [ql, qp, qz] = List.map v ["tr.a", "tr.p", "tr.z"]
  fun chain_there (chain_class, listed_in) (l, p) y =
    Exists ("tr.z", conj [Set qz, In (Triple (l, p, qz), chain_class), In (Ordered (with_fact Stage00Rules.theorem qz, y), listed_in)])
  fun all_there (chain_class, listed_in) y =
    every ["tr.a", "tr.p"] (chain [Set ql, Set qp, In (Ordered (with_fact R.proved (Ordered (ql, qp)), all_l), listed_in)] (chain_there (chain_class, listed_in) (ql, qp) y))
  fun conclusion (translator, results, correct_source, correct_target, chain_class, listed_in) =
    let val (s1, y1) = (v s1_name, v y1_name)
    in every ["tr.steps", "tr.facts"] (chain [Set all_s, Set all_l, In (Ordered (all_s, all_l), correct_source)]
         (Exists (s1_name, Exists (y1_name, conj [Set s1, Set y1, In (Ordered (s1, y1), correct_target), In (Triple (translator, all_s, s1), results), all_there (chain_class, listed_in) y1])))) end
  val translator_statement = conclusion (coded D.translator, Results, CorrectSteps R.stage01_rules, CorrectSteps Stage00Rules.stage00_rules, Stage00Rules.Chains, Listed)
  val named_law =
    let
      val hyps = [Set all_s, Set all_l, In (Ordered (all_s, all_l), c2)]
      val known = List.map assume hyps
      val both = from_tuple step_body [all_s, all_l] (use (List.last known) (values every_step [Ordered (all_s, all_l)]) :: known)
      val goods = ListPair.mapEq (fn (n, th) => is (all_good n all_l) th) (ten, split (and_right both) 10)
      val start = Tr.start loop
      val th = open_translation (all_s, all_l) (is (translated (all_s, all_l)) (and_left both)) (fn (s1, y1) => fn ths =>
        let
          val s1_set :: y1_set :: right :: run :: rest = ths
          val all_chained = List.last rest
          val (_, run) = run_program {known = s1_set :: known @ program_sets, unfold = fn _ => fn _ => fn _ => (Set_tree s1, run)} [Any loop] start (Set_tree all_s)
          val there =
            let
              val hyps = [Set ql, Set qp, occ (with_fact R.proved (Ordered (ql, qp)), all_l)]
              val here = List.map assume hyps
              val laws = is (laws_of (X "tr.a")) (and_left (cut here (values (List.nth (goods, 8)) [ql, qp])))
              val has = is (has_values ql) (#1 (parts_of_laws (X "tr.a") (and_left laws)))
              val chains_here = is (proved_chains (ql, qp) y1) (cut here (values all_chained [ql, qp]))
              val th = with_value "tr.z'" (List.take (here, 2)) (X "tr.a", X "tr.p") has (fn z => fn ths => fn _ =>
                let val [z_set, is_z, _] = ths
                    fun body z = conj [Set z, is_chain (ql, qp, z), occ (with_fact Stage00Rules.theorem z, y1)]
                in witness (z, "tr.z", body qz) (is (body z) (join [z_set, is_z, cut [z_set, is_z] (values chains_here [z])])) end)
            in is (all_there (im, oc) y1) (close ["tr.a", "tr.p"] (given hyps th)) end
          fun body (s1, y1) = conj [Set s1, Set y1, correct (s1, y1), gives (coded start, all_s, s1), all_there (im, oc) y1]
        in witness (s1, s1_name, Exists (y1_name, body (v s1_name, v y1_name))) (witness (y1, y1_name, body (s1, v y1_name)) (join [s1_set, y1_set, right, run, there])) end)
    in close ["tr.steps", "tr.facts"] (given hyps th) end

  (* ---- the programs for their names: each uses only those before it ---- *)
  fun more entries =
    let
      val entries = add_does (D.imp_name, D.imp_program) entries
      val entries = List.foldl (fn (program, entries) => add_does program entries) entries D.recursion_programs
    in List.foldl (fn ({law, number, ...} : step_law, entries) =>
         let val p = #2 (valOf (List.find (fn (j, _) => j = number) D.new_steps)) in add_law [] (#name p, D.part_program p, #law law) entries end) entries step_laws end
  (* s, l: for a correct proof s in Stage01 the program gives a correct proof in Stage00. For each sequent (l, p) that s proves, it proves (l => p) *)
  val translator_correct =
    let
      val th = about_results (without_names more named_law)
      val source_clauses = correct_clauses oc R.stage01_rules
      val th = List.foldl (fn (m, th) => with_class m th) th (List.map K_.P.M.meaning
        [("tr.cr", Clauses.Least target_clauses, target_clauses), ("tr.c2", Clauses.Least source_clauses, source_clauses),
         ("tr.im", Stage00Rules.Chains, chain_clauses), ("pf.oc", Listed, listed_clauses)])
    in is translator_statement th end

  (* s, l, p: if s is a correct proof in Stage01 and it proves p from the empty list, then the program gives steps s1 for s, the checker for the
     rules of Stage00 accepts s1, and p is in its result. accepted: what CompleteChecker.accepted_law says about the rules of Stage00 *)
  fun theorem_kept (s1, y1) =
    conj [Set s1, Set y1, In (Triple (coded D.translator, all_s, s1), Results), In (Triple (coded (checker Stage00Rules.stage00_rules), s1, y1), Results),
      In (Ordered (with_fact Stage00Rules.theorem qp, y1), Listed)]
  val from_nothing = In (Ordered (with_fact R.proved (Ordered (Nil, qp)), all_l), Listed)
  val kept_hyps = [Set all_s, Set all_l, Set qp, In (Ordered (all_s, all_l), CorrectSteps R.stage01_rules), from_nothing]
  val theorems_statement = every ["tr.steps", "tr.facts", "tr.p"] (chain kept_hyps (Exists (s1_name, Exists (y1_name, theorem_kept (v s1_name, v y1_name)))))
  fun theorems_kept accepted =
    let
      val known = List.map assume kept_hyps
      val th = cut [hd known, List.nth (known, 1), List.nth (known, 3)] (values translator_correct [all_s, all_l])
      val nil_back = values (with_class (K_.P.M.meaning ("tr.im", Stage00Rules.Chains, chain_clauses)) chain_nil_back) [qp, v "tr.z'"]
      val (s1, y1) = new_pair ()
      val th = take s1 th (fn h => take y1 h (fn h =>
        let
          val [s1_set, y1_set, right, run, all] = split h 5
          val (s1, y1) = (v s1, v y1)
          val checked = cut [s1_set, y1_set, right] (values accepted [s1, y1])
          val there = take "tr.z'" (cut [code_set 5 [], List.nth (known, 2), List.last known] (values all [Nil, qp])) (fn h =>
            let val [z_set, is_z, there] = split h 3
            in Q.replace [cut [List.nth (known, 2), z_set, is_z] nil_back] there (In (Ordered (with_fact Stage00Rules.theorem qp, y1), Listed)) end)
          val parts = is (theorem_kept (s1, y1)) (join [s1_set, y1_set, run, checked, there])
        in witness (s1, s1_name, Exists (y1_name, theorem_kept (v s1_name, v y1_name))) (witness (y1, y1_name, theorem_kept (s1, v y1_name)) parts) end))
    in is theorems_statement (close ["tr.steps", "tr.facts", "tr.p"] (given kept_hyps th)) end
end;
