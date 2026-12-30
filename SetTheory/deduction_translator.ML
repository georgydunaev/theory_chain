(* theory_chain/SetTheory/deduction_translator.ML: a program that turns proofs in Stage01 into proofs in Stage00. Load after translator.ML and
   stage00_rules.ML. Definitions only. This is the third part of 4.1 in ../STEPS.txt.

   Stage00 has no assumptions. So for each step that proves p from the list l of assumptions, the program proves (l => p): this is p, if l is
   empty, and it is (l' => (a -> p)), if l is the list l' with one more formula a. The proof on paper is in ../Stage01/THEOREM.md. The programs
   (a) to (e) there are here lift_all, occurs, compose_all, general_all and inside, each by recursion over a list. *)
structure DeductionTranslator =
struct
  local
    open Terms Names CodeNames ProgramNames CheckerNames Translator Stage00Rules
    val [l, m, i, j, a, b, c, d, p, q, r, z1, z2, z3] = List.map X ["l", "m", "i", "j", "a", "b", "c", "d", "p", "q", "r", "z1", "z2", "z3"]
    fun cons (p, l) = C (6, D (p, l)) fun member (a, b) = C (3, D (a, b)) fun no p = to (p, bottom)
    val rule = rule_of stage00_rules
    fun weakening (p, q) = rule 22 [("p", p), ("q", q)]                          (* (p -> (q -> p)) *)
    fun frege (p, q, r) = rule 23 [("p", p), ("q", q), ("r", r)]
    fun mp (p, q) = rule 27 [("p", p), ("q", q)]
    fun formulas ps = List.map is_formula ps
  in
    (* ---- parts without recursion ---- *)
    (* from q: (p -> q) *)
    val lift = part "de.lift" ["p", "q"] (formulas [p, q] @ [is_theorem q]) [is_theorem (to (p, q))] [weakening (q, p), mp (q, to (p, q))]
    fun lifted (p, q) = use_part lift [("p", p), ("q", q)]
    (* from (p -> q) and (q -> r): (p -> r) *)
    val follow = part "de.follow" ["p", "q", "r"] (formulas [p, q, r] @ [is_theorem (to (p, q)), is_theorem (to (q, r))]) [is_theorem (to (p, r))]
      [lifted (p, to (q, r)), frege (p, q, r), mp (to (p, to (q, r)), to (to (p, q), to (p, r))), mp (to (p, q), to (p, r))]
    fun followed (p, q, r) = use_part follow [("p", p), ("q", q), ("r", r)]
    val identity = part "de.identity" ["p"] [is_formula p] [is_theorem (to (p, p))]
      let val pp = to (p, p)
      in [weakening (p, pp), frege (p, pp, p), mp (to (p, to (pp, p)), to (to (p, pp), pp)), weakening (p, p), mp (to (p, pp), pp)] end
    fun identical p = use_part identity [("p", p)]
    (* from (a -> (b -> c)): ((d -> a) -> ((d -> b) -> (d -> c))) *)
    val compose = part "de.compose" ["d", "a", "b", "c"] (formulas [d, a, b, c] @ [is_theorem (to (a, to (b, c)))])
      [is_theorem (to (to (d, a), to (to (d, b), to (d, c))))]
      let val bc = to (b, c)
      in [lifted (d, to (a, bc)), frege (d, a, bc), mp (to (d, to (a, bc)), to (to (d, a), to (d, bc))), frege (d, b, c),
          followed (to (d, a), to (d, bc), to (to (d, b), to (d, c)))] end
    (* from ((all i a) -> b): ((all i (d -> a)) -> (d -> b)), if i is not free in d *)
    val general = part "de.general" ["i", "d", "a", "b"] (formulas [d, a, b] @ [fact StageRules.not_free [i, d], is_theorem (to (all (i, a), b))])
      [is_theorem (to (all (i, to (d, a)), to (d, b)))]
      let val e = all (i, a)
      in [rule 26 [("i", i), ("p", d), ("q", a)], lifted (d, to (e, b)), frege (d, e, b), mp (to (d, to (e, b)), to (to (d, e), to (d, b))),
          followed (all (i, to (d, a)), to (d, e), to (d, b))] end
    val basic_parts = [lift, follow, identity, compose, general]

    (* ---- the programs by recursion over a list l: input (self, (l, more)). For the list Nil, and for the list cons (d, l) ---- *)
    type recursion = {name : string, more : pattern, needs : pattern list, for_nil : command list, for_cons : command list}
    val [imp_name, form_name, lift_all_name, compose_all_name, general_all_name, occurs_name, inside_name] =
      ["de.imp", "de.form", "de.lift_all", "de.compose_all", "de.general_all", "de.occurs", "de.inside"]
    fun steps known list = List.rev (#commands (List.foldl (fn (step, script) => step script) {known = known, commands = []} list) : command list)
    fun env_of name l more = D (X name, D (l, more))
    fun call name (l, more) ({known, commands} : script) makes : script =
      {known = makes @ known, commands = Call (Any (Variable name), D (K (Variable name), D (l, more))) :: commands}
    fun calls name input makes script = call name input script makes
    fun again name input makes ({known, commands} : script) : script = {known = makes @ known, commands = Again (name, D input) :: commands}
    fun compute x (l, p) ({known, commands} : script) : script = {known = known, commands = Compute (x, imp_name, D (l, p)) :: commands}
    (* the value (l => p) *)
    val imp_program =
      let val [l, p] = List.map (place_in (D (D (X "self", D (X "l", X "p")), X "rest"))) ["l", "p"]
          val self = Fst val (l, p) = (Seq (Snd, Fst), Seq (Snd, Snd))
          val (head, tail) = (Seq (l, Seq (Snd, Fst)), Seq (l, Seq (Snd, Snd)))
      in If (l, Const Nil, p, Seq (Both (self, Both (self, Both (tail, Both (Const (number 2), Both (head, p))))), Go)) end
    (* (l => p) is a formula *)
    val form : recursion = {name = form_name, more = p, needs = [is_formula p], for_nil = [],
      for_cons = steps (formulas [d, p]) [formula (to (d, p)), again form_name (l, to (d, p)) []]}
    (* from p: (l => p) *)
    val lift_all : recursion = {name = lift_all_name, more = p, needs = [is_formula p, is_theorem p], for_nil = [],
      for_cons = steps (formulas [d, p] @ [is_theorem p]) [lifted (d, p), formula (to (d, p)), again lift_all_name (l, to (d, p)) []]}
    (* from (a -> (b -> c)): ((l => a) -> ((l => b) -> (l => c))) *)
    val compose_all : recursion = {name = compose_all_name, more = tuple [a, b, c], needs = formulas [a, b, c] @ [is_theorem (to (a, to (b, c)))], for_nil = [],
      for_cons = steps (formulas [d, a, b, c] @ [is_theorem (to (a, to (b, c)))])
        ([use_part compose [("d", d), ("a", a), ("b", b), ("c", c)]] @ List.map (fn t => formula (to (d, t))) [a, b, c] @
         [again compose_all_name (l, tuple (List.map (fn t => to (d, t)) [a, b, c])) []])}
    (* from ((all i a) -> b): ((all i (l => a)) -> (l => b)), if i is free in no formula of l *)
    val general_all : recursion = {name = general_all_name, more = tuple [i, a, b], needs = formulas [a, b] @ [is_theorem (to (all (i, a), b))], for_nil = [],
      for_cons = steps (formulas [d, a, b] @ [fact StageRules.not_free [i, d], is_theorem (to (all (i, a), b))])
        [use_part general [("i", i), ("d", d), ("a", a), ("b", b)], formula (to (d, a)), formula (to (d, b)),
         again general_all_name (l, tuple [i, to (d, a), to (d, b)]) []]}
    (* from (a -> p), if a occurs in l: (l => p). Two cases for the list cons (d, l): a is d, or not *)
    val occurs_more = tuple [a, p]
    val occurs_here = steps (formulas [a, p] @ [is_theorem (to (a, p))]) [formula (to (a, p)), calls lift_all_name (l, to (a, p)) []]
    val occurs_later = steps (formulas [a, d, p] @ [is_theorem (to (a, p))])
      [weakening (p, d), followed (a, p, to (d, p)), again occurs_name (l, tuple [a, to (d, p)]) []]
    (* from (l => p), if what occurs in l occurs in m: (m => p) *)
    val inside_more = tuple [m, p]
    fun implies_two l (p, q) =                             (* from ((l => (p -> q)) -> ((l => p) -> (l => q))), and the two premises: (l => q) *)
      [compute "z1" (l, to (p, q)), compute "z2" (l, p), compute "z3" (l, q),
       fn {known, commands} => {known = [is_formula z2, is_formula z3, is_theorem (to (z1, to (z2, z3))), is_theorem z1, is_theorem z2] @ known, commands = commands},
       mp (z1, to (z2, z3)), mp (z2, z3)]
    (* a proof of ((l => (p -> q)) -> ((l => p) -> (l => q))), and that these are formulas *)
    fun composed_for l (p, q) =
      [identical (to (p, q)), calls compose_all_name (l, tuple [to (p, q), p, q]) [], calls form_name (l, p) [], calls form_name (l, q) []]
    val inside : recursion = {name = inside_name, more = inside_more, needs = [is_formula p], for_nil = steps [] [calls lift_all_name (m, p) []],
      for_cons = steps (formulas [d, p]) ([formula (to (d, p)), again inside_name (l, tuple [m, to (d, p)]) [], identical d,
        calls occurs_name (m, tuple [d, d]) []] @ composed_for m (d, p) @ implies_two m (d, p))}
    fun recursion_program for_cons ({name, more, for_nil, ...} : recursion) =
      If (place_in (env_of name l more) "l", Const Nil, writer (env_of name l more) for_nil, for_cons)
    fun simple_recursion (r as {name, more, for_cons, ...} : recursion) = recursion_program (writer (env_of name (cons (d, l)) more) for_cons) r
    val occurs_program =
      let val env = env_of occurs_name (cons (d, l)) occurs_more
      in If (place_in env "d", place_in env "a", writer env occurs_here, writer env occurs_later) end

    (* ---- one step ((digits, values), s), where s are the translated steps so far ---- *)
    (* the program for i and p writes that p is a formula, for any i *)
    fun known_formula p ({known, commands} : script) : script =
      {known = is_formula p :: known, commands = Call (Any (Variable self_name), D (K (Variable self_name), D (p, p))) :: commands}
    fun values_env k = D (X "ds", tuple (List.map X (#variables (List.nth (StageRules.stage01_rules, k) : rule))))
    fun axiom_step (k, new, values, ps, known, p) =
      (k, steps known (List.map known_formula ps @ [rule new values, formula p, calls lift_all_name (l, p) []]))
    val new_steps =
      [axiom_step (30, 22, [("p", p), ("q", q)], [], formulas [p, q], to (p, to (q, p))),
       axiom_step (31, 23, [("p", p), ("q", q), ("r", r)], [], formulas [p, q, r], to (to (p, to (q, r)), to (to (p, q), to (p, r)))),
       axiom_step (32, 24, [("p", p)], [], formulas [p], to (no (no p), p)),
       axiom_step (33, 25, [("i", i), ("p", p), ("q", q), ("j", j)], [p, q],
         [fact StageRules.free_for [j, i, p], fact StageRules.becomes [j, i, p, q]], to (all (i, p), q)),
       axiom_step (34, 26, [("i", i), ("p", p), ("q", q)], [p], [is_formula q, fact StageRules.not_free [i, p]], to (all (i, to (p, q)), to (p, all (i, q)))),
       (35, steps [is_formula p] [identical p, calls occurs_name (l, tuple [p, p]) []]),
       (36, steps [is_formula q] ([known_formula p] @ composed_for l (p, q) @ implies_two l (p, q))),
       (37, let val e = all (i, p)
            in steps [] [known_formula p, identical e, calls general_all_name (l, tuple [i, p, e]) [], calls form_name (l, e) [],
                 compute "z1" (l, p), compute "z2" (l, e),
                 fn {known, commands} => {known = [is_formula z2, is_theorem (to (all (i, z1), z2)), is_theorem z1] @ known, commands = commands},
                 rule 28 [("i", i), ("p", z1)], mp (all (i, z1), z2)] end),
       (38, []),
       (39, steps [] [known_formula p, calls inside_name (l, tuple [m, p]) []]),
       axiom_step (40, 29, [("p", p)], [p], [fact StageRules.axiom [p]], p)]
    val dropped_rules = List.tabulate (30 - shared, fn i => shared + i)
    val step_program =
      let fun is (k, yes) no = If (Seq (Fst, Fst), Const (digits_term k), yes, no)
          val copy = Both (Const (number 6), Input)
          fun other k = Both (Const (number 6), Both (Both (Const (digits_term k), Seq (Fst, Snd)), Snd))
      in List.foldr (fn (choice, no) => is choice no) copy
           (List.map (fn (k, commands) => (k, writer (values_env k) commands)) new_steps @
            List.tabulate (4, fn n => (41 + n, other (first_axiom + n))) @ List.map (fn k => (k, Snd)) dropped_rules) end

    (* ---- the programs without names ---- *)
    val recursions = [(form_name, simple_recursion form), (lift_all_name, simple_recursion lift_all), (compose_all_name, simple_recursion compose_all),
      (general_all_name, simple_recursion general_all), (occurs_name, occurs_program), (inside_name, simple_recursion inside)]
    val names =
      let fun add ((name, program), names) = (name, named names program) :: names
      in List.foldl add [] ((self_name, valOf (Option.map #2 (List.find (fn (x, _) => x = self_name) Translator.names))) ::
           List.map (fn p : part => (#name p, program_of p)) basic_parts @ [(imp_name, imp_program)] @ recursions) end
    val translate_step = named names step_program
    val translator = start (coded (translate_loop translate_step))
  end
end;
