(* theory_chain/SetTheory/class_translator.ML: a program that turns proofs in Stage04 into proofs in Stage03. Load after exchange_translator.ML.
   Definitions only. This is the last part of 4.1 in ../STEPS.txt. The proof on paper is in ../Stage04/THEOREM.md.

   A formula p of Stage04 has a translation without class terms, and a term a has one for each name n: a formula that says "n is a". They are
   those of translation.ML. The variables of Stage04 are letters, and the names n0 to n3 are no letters.
   The rules of Stage04 are those of Stage03 with the same numbers, and 44 more. The steps with the old rules are copied. For each new rule
   there is a part: it writes a proof of what the new fact says about the translations. [WHY] The facts of Stage04, as "p is an expression" or
   "q is p with the term t for i", are steps of the proof. So the parts need no recursion: they use what was written for the premises. *)
structure ClassTranslator =
struct
  local
    open Terms Names CodeNames ProgramNames CheckerNames Translator
    val nil_list = C (5, none)
    fun cons (p, l) = C (6, D (p, l))
    fun member (a, b) = C (3, D (a, b)) fun no p = to (p, bottom)
    fun conj (p, q) = no (to (p, no q)) fun both (p, q) = conj (to (p, q), to (q, p)) fun some (i, p) = no (all (i, no p))
    fun list l = fact StageRules.list [l]
    fun not_free (x, p) = fact StageRules.not_free [x, p]
    fun free_for (t, x, p) = fact StageRules.free_for [t, x, p]
    fun becomes (t, x, p, q) = fact StageRules.becomes [t, x, p, q]
    fun none_free (x, l) = fact StageRules.free_in_none [x, l]
    fun occurs (p, l) = fact StageRules.occurs [p, l]
    fun inside (l, m) = fact StageRules.inside [l, m]
    fun formulas ps = List.map is_formula ps
    fun concat_map f xs = List.concat (List.map f xs)
    fun distinct ps = List.foldl (fn (p, qs) => if List.exists (fn q => p = q) qs then qs else qs @ [p]) [] ps
    fun all_steps steps script = List.foldl (fn (step, script) => step script) script steps
    fun put_values found p = case p of
        X x => (case List.find (fn (y, _) => x = y) found of SOME (_, a) => a | NONE => p)
      | K _ => p | D (a, b) => D (put_values found a, put_values found b) | C (n, a) => C (n, put_values found a)
    fun variables_of ps =
      let fun all p xs = case p of X x => if List.exists (fn y => y = x) xs then xs else xs @ [x] | K _ => xs | D (a, b) => all b (all a xs) | C (_, a) => all a xs
      in List.foldl (fn (p, xs) => all p xs) [] ps end
    fun is_program x = Char.contains x #"."
  in
    (* ---- the names n0, n1, n2, n3, and the forms of the translations ---- *)
    fun new_name n = C (8 + n, none)
    val [n0, n1, n2, n3] = List.tabulate (4, new_name)
    fun letter x = C (1, X x)
    fun same_as (n, i) = all (n0, both (member (n0, n), member (n0, i)))          (* (n = i) *)
    fun is_set i = some (n0, member (i, n0))
    fun class_law (n, i, p) = both (member (i, n), conj (is_set i, p))
    fun is_class (n, i, p) = all (i, class_law (n, i, p))                         (* the class n is {i | p} *)
    fun in_second (x, s) = some (n2, conj (s, member (x, n2)))
    fun atom (r, s) = some (n1, conj (r, in_second (n1, s)))                      (* the element is r and the class is s *)

    (* ---- the library ----
       [WHY] A part uses other parts, many of them often. As constants in each program they would make the whole program much too large. So all
       are in the input, in library: a tuple of all programs, where those that are used most have the shortest way. A program gets it with
       its other values and gives it to the programs that it runs. So each program is written only once. The variables have the names of the programs *)
    val (tr_name, list_name) = ("ct.translation", "ct.list")
    fun tree_of _ [] = raise Fail "ClassTranslator: tree_of"
      | tree_of leaf xs =                                  (* (weight, pattern): as in the code of Huffman *)
          let
            fun insert (a as (w : int, _), ps) = case ps of [] => [a] | (b as (w', _)) :: rest => if w <= w' then a :: ps else b :: insert (a, rest)
            fun join [(_, p)] = p | join ((w, p) :: (w', q) :: rest) = join (insert ((w + w', D (q, p)), rest)) | join [] = raise Fail "tree_of"
          in join (List.foldl insert [] (List.map leaf xs)) end
    val library = tree_of (fn (w, x) => (w, X x))
      [(230, "tr.itself"), (100, "tr.lift"), (60, "tr.under"), (60, "tr.follow"), (30, "tr.identity"), (60, "tr.composed"), (10, "tr.monotone"),
       (35, "ct.first"), (25, "ct.second"), (35, "ct.join"), (25, "ct.turned"), (25, "ct.some"), (35, "ct.from"), (30, "ct.same"), (2, "ct.atom"),
       (40, "ct.same.formula"), (60, "ct.same.free"), (15, "ct.same.put"), (10, "ct.same.here"), (10, "ct.same.name"),
       (30, "ct.class.formula"), (30, "ct.class.free"), (15, "ct.class.free0"), (10, "ct.class.put"),
       (2, "ct.links"), (4, "ct.at"), (2, "ct.letters"), (1, "ct.law1"), (1, "ct.law2"), (1, "ct.rename"), (1, "ct.set"), (100, tr_name), (10, list_name)]
    val library_names = variables_of [library]

    (* ---- the parts. different: pairs of variables that must be different. layers: the same with larger inputs, where also the values are that
       are often used in the commands. Only the last one has the commands. The others have only one command: each calls the one before it in the list ---- *)
    type class_part = {part : part, layers : part list, different : (pattern * pattern) list}
    val made = ref ([] : class_part list)                  (* the last first *)
    fun of_name name = List.find (fn {part, ...} : class_part => #name part = name) (!made)
    (* it is seen from the form that two values are different: codes with different numbers *)
    fun seen_different (C (m, _), C (n, _)) = m <> n | seen_different _ = false
    fun match pattern actual found =
      case (pattern, actual) of
        (X x, _) => if is_program x orelse List.exists (fn (y, _) => y = x) found then found else (x, actual) :: found
      | (D (a, b), D (a', b')) => match b b' (match a a' found) | (C (_, a), C (_, b)) => match a b found | _ => found
    fun needed_different commands =
      let
        fun of_command c =
          let val (pairs, found) = case c of
                  Step (k, ts) => let val {variables, different, ...} = List.nth (StageRules.stage03_rules, k) : rule in (different, ListPair.zipEq (variables, ts)) end
                | Through (f, a) => (case of_name f of SOME {part, different, ...} => (different, match (#env part) a []) | NONE => ([], []))
                | _ => ([], [])
          in List.map (fn (a, b) => (put_values found a, put_values found b)) pairs end
        fun once ((a, b), ps) = if seen_different (a, b) orelse List.exists (fn p => p = (a, b) orelse p = (b, a)) ps then ps else ps @ [(a, b)]
      in List.foldl once [] (concat_map of_command commands) end
    (* the values that are worth a place of their own in the input: how much shorter the program gets *)
    val step_cost = 2                                      (* about: one step on the way to a place, in units of a pair of programs *)
    fun values_in command = case command of Step (_, ts) => ts | Through (_, D (_, a)) => [a] | Through (_, a) => [a] | Call (_, a) => [a] | _ => []
    fun larger_envs env commands =
      let
        val values = concat_map values_in commands
        val way = 3 * step_cost
        fun is_small p = case p of X _ => true | K _ => true | C (_, K _) => true | _ => false
        fun cost chosen p =
          if is_small p then (case p of X _ => way | _ => 2) else if List.exists (fn q => p = q) chosen then way else
          case p of D (a, b) => 1 + cost chosen a + cost chosen b | C (_, a) => 3 + cost chosen a | _ => 2
        fun parts p = if is_small p then [] else p :: (case p of D (a, b) => parts a @ parts b | C (_, D (a, b)) => parts a @ parts b | C (_, a) => parts a | _ => [])
        fun choose chosen =
          let
            (* how often each value is built, if the chosen ones are taken from the input *)
            fun uses p = if is_small p then [] else if List.exists (fn q => p = q) chosen then [p] else
              p :: (case p of D (a, b) => uses a @ uses b | C (_, a) => uses a | _ => [])
            val all = concat_map uses values @ concat_map (fn p => tl (parts p)) chosen
            fun count (p, []) = [(p, 1)] | count (p, (q, n) :: rest) = if p = q then (q, n + 1) :: rest else (q, n) :: count (p, rest)
            val counted = List.foldl count [] all
            fun gain (p, n) = if List.exists (fn q => p = q) chosen then 0 else n * cost chosen p - (cost chosen p + n * way)
            val best = List.foldl (fn (a, (g, b)) => let val g' = gain a in if g' > g then (g', SOME (#1 a)) else (g, b) end) (80, NONE) counted
          in case best of (_, SOME p) => choose (chosen @ [p]) | _ => chosen end
        val chosen = choose []
        fun uses_of q = List.foldl (op +) 0 (List.map (fn p =>
          let fun n p = if p = q then 1 else if is_small p orelse List.exists (fn r => p = r) chosen then 0 else case p of D (a, b) => n a + n b | C (_, a) => n a | _ => 0 in n p end) values)
        val calls = List.length (List.filter (fn Through _ => true | _ => false) commands)
        val leaves = (if List.exists (fn x => is_program x) (variables_of [env]) then [(3 * calls + 1, library)] else []) @
          List.map (fn p => (uses_of p, p)) (List.map X (List.filter (not o is_program) (variables_of [env])) @ chosen)
        (* a value that has others in it is built after these. So they come in layers, and then all get their places *)
        fun size p = case p of D (a, b) => size a + size b | C (_, a) => 1 + size a | _ => 1
        fun smaller_first (p, ps) = case ps of [] => [p] | q :: rest => if size p <= size q then p :: ps else q :: smaller_first (p, rest)
        val levels = List.foldl (fn (p, found) =>
          let val inner = tl (parts p)
          in (p, List.foldl Int.max 0 (List.map (fn (q, n) => if List.exists (fn r => q = r) inner then n + 1 else 0) found)) :: found end) [] (List.foldl smaller_first [] chosen)
        fun level p = #2 (valOf (List.find (fn (q, _) => p = q) levels))
        val top = List.foldl Int.max 0 (List.map level chosen)
        fun layers n env = if n >= top then [tree_of (fn a => a) leaves] else
          let val env = D (env, tree_of (fn p => (1, p)) (List.filter (fn p => level p = n) chosen)) in env :: layers (n + 1) env end
      in if List.null chosen then [] else layers 0 env end
    val library_name = "ct.library"
    fun with_library xs = D (library, tuple (List.map X xs))
    fun class_part name xs needs makes steps : class_part =
      let
        val {known, commands} = all_steps steps {known = needs, commands = []}
        val _ = List.app (fn p => if List.exists (fn q => q = p) known then () else raise Fail ("ClassTranslator: " ^ name ^ " does not prove all")) makes
        val commands = List.rev commands
        fun make name env commands : part = {name = name, env = env, needs = needs, makes = makes, commands = commands}
        fun names 0 = name | names n = name ^ "." ^ Int.toString n
        fun build (n, env) [] = [make (names n) env commands]
          | build (n, env) (next :: rest) = build (n + 1, next) rest @ [make (names n) env [Call (Any (Variable (names (n + 1))), next)]]
        val env = with_library xs
        val layers = build (0, env) (larger_envs env commands)       (* the part itself is the last one *)
        val p = {part = List.last layers, layers = layers, different = needed_different commands}
      in made := p :: !made; p end
    (* a command that runs a part from the library *)
    fun run_part ({name, env, needs, makes, ...} : part) values ({known, commands} : script) : script =
      {known = List.map (put_values values) makes @ known, commands = Through (name, put_values values env) :: commands}

    (* ---- facts that follow from the form of a formula. For a variable, the fact must be there.
       shapes: the parts for the forms "n is i" and "n is {i | p}", with the values of their variables, if there are any yet. For put, the first
       argument says what a formula is after t was put for x ---- *)
    type found = (class_part * (string * pattern) list) option
    type shapes = {formula : pattern -> found, free : pattern * pattern -> found, put : (pattern -> pattern) -> pattern * pattern * pattern -> found}
    type forms = {rule : int -> (string * pattern) list -> script -> script, need : pattern -> script -> script, use : part -> (string * pattern) list -> script -> script}
    (* p[t/x] *)
    fun moved ({known, ...} : script) (t, x) p =
      let
        fun look p = List.find (fn C (3, D (t', D (x', D (p', _)))) => t' = t andalso x' = x andalso p' = p | _ => false) known
        fun go p =
          case (look p, p) of
            (SOME (C (_, D (_, D (_, D (_, q))))), _) => q
          | (_, C (0, _)) => p
          | (_, C (2, D (p, q))) => to (go p, go q)
          | (_, C (4, D (k, q))) => if k = x then p else all (k, go q)
          | (_, C (3, D (a, b))) => member (if a = x then t else a, if b = x then t else b)
          | _ => raise Fail "ClassTranslator: moved"
      in go p end
    fun forms_with ({formula, free, put} : shapes) : forms =
      let
        (* the fact p is there after this *)
        fun need p script =
          if has p script then script else
          case p of
            C (0, a) => with_shape (formula a) (fn () => is_a_formula a) script
          | C (1, D (x, a)) => with_shape (free (x, a)) (fn () => is_not_free x a) script
          | C (2, D (t, D (x, a))) => with_shape (put (moved script (t, x)) (t, x, a)) (fn () => is_free_for (t, x) a) script
          | C (3, D (t, D (x, D (a, b)))) => with_shape (put (moved script (t, x)) (t, x, a)) (fn () => is_put (t, x) (a, b)) script
          | C (4, C (5, _)) => rule 22 [] script
          | C (4, C (6, D (p, l))) => rule 23 [("p", p), ("l", l)] script
          | C (5, D (p, C (6, D (q, l)))) => if p = q then rule 24 [("p", p), ("l", l)] script else rule 25 [("p", p), ("q", q), ("l", l)] script
          | C (6, D (x, C (5, _))) => rule 26 [("i", x)] script
          | C (6, D (x, C (6, D (p, l)))) => rule 27 [("i", x), ("p", p), ("l", l)] script
          | C (7, D (C (5, _), m)) => rule 28 [("m", m)] script
          | _ => raise Fail "ClassTranslator: a fact is not there"
        and with_shape shape other script =
          case shape of SOME ({part, ...} : class_part, values) => use part values script | NONE => other () script
        and rule k values script =
          let val {variables, premises, result, ...} = List.nth (StageRules.stage03_rules, k) : rule
              val {known, commands} = all_steps (List.map (need o put_values values) premises) script
          in {known = put_values values result :: known, commands = Step (k, List.map (put_values values o X) variables) :: commands} end
        and use (p as {name, env, needs, makes, ...} : part) values script =
          let val {known, commands} = all_steps (List.map (need o put_values values) needs) script
          in {known = List.map (put_values values) makes @ known, commands = Through (name, put_values values env) :: commands} end
        and is_a_formula a =
          case a of
            C (0, _) => rule 0 [] | C (2, D (p, q)) => rule 2 [("p", p), ("q", q)]
          | C (4, D (i, p)) => rule 3 [("i", i), ("p", p)] | C (3, D (i, j)) => rule 1 [("i", i), ("j", j)] | _ => raise Fail "ClassTranslator: not known to be a formula"
        and is_not_free x a =
          case a of
            C (0, _) => rule 4 [("i", x)]
          | C (3, D (a, b)) => if a = x orelse b = x then raise Fail "ClassTranslator: it is free" else rule 5 [("i", x), ("j", a), ("k", b)]
          | C (2, D (p, q)) => rule 6 [("i", x), ("p", p), ("q", q)]
          | C (4, D (k, p)) => if k = x then rule 7 [("i", x), ("p", p)] else rule 8 [("i", x), ("j", k), ("p", p)]
          | _ => raise Fail "ClassTranslator: is_not_free"
        and is_free_for (t, x) a =
          let val here = [("i", x), ("j", t)]
          in case a of
               C (0, _) => rule 9 here
             | C (3, D (a, b)) => rule 10 (("a", a) :: ("b", b) :: here)
             | C (2, D (p, q)) => rule 11 (("p", p) :: ("q", q) :: here)
             | C (4, D (k, p)) => rule (if k = x orelse k = t then 12 else 13) (("k", k) :: ("p", p) :: here)
             | _ => raise Fail "ClassTranslator: is_free_for" end
        and is_put (t, x) (a, b) =
          let val here = [("i", x), ("j", t)]
          in case (a, b) of
               (C (0, _), _) => rule 14 here
             | (C (3, D (a, b)), _) => (case (a = x, b = x) of (true, true) => rule 15 here | (true, false) => rule 16 (("b", b) :: here)
                  | (false, true) => rule 17 (("a", a) :: here) | _ => rule 18 (("a", a) :: ("b", b) :: here))
             | (C (2, D (p, q)), C (2, D (p', q'))) => rule 19 (("p", p) :: ("q", q) :: ("p'", p') :: ("q'", q') :: here)
             | (C (4, D (k, p)), C (4, D (_, p'))) => if k = x then rule 20 (("p", p) :: here) else rule 21 (("k", k) :: ("p", p) :: ("p'", p') :: here)
             | _ => raise Fail "ClassTranslator: is_put" end
      in {rule = rule, need = need, use = use} end
    (* the values n and i, if p is "n is i" or its part for one n0. The same for n, i and q, if it is "n is {i | q}" *)
    fun body_of p = case p of C (4, D (_, p)) => p | _ => p
    fun form_same p =
      case body_of p of
        C (2, D (C (2, D (C (2, D (C (3, D (_, n)), C (3, D (_, i)))), _)), _)) =>
          if p = same_as (n, i) orelse p = body_of (same_as (n, i)) then SOME (n, i) else NONE
      | _ => NONE
    fun form_class p =
      case body_of p of
        C (2, D (C (2, D (C (2, D (C (3, D (i, n)), C (2, D (C (2, D (_, C (2, D (q, _)))), _)))), _)), _)) =>
          if p = is_class (n, i, q) orelse p = class_law (n, i, q) then SOME (n, i, q) else NONE
      | _ => NONE
    val no_shapes : shapes = {formula = fn _ => NONE, free = fn _ => NONE, put = fn _ => fn _ => NONE}
    local
      val {need, ...} = forms_with no_shapes
      val [n, i, x, t, p, p'] = List.map X ["n", "i", "x", "t", "p", "p'"]
      val (e, c) = (same_as (n, i), is_class (n, i, p))
      fun shape name xs needs makes = class_part name xs needs makes (List.map need makes)
      fun put_makes (a, b) = [free_for (t, x, a), becomes (t, x, a, b)]
      val same_formula = shape "ct.same.formula" ["n", "i"] [] (formulas [e, body_of e])
      val same_free = shape "ct.same.free" ["x", "n", "i"] [] [not_free (x, e)]
      val same_put = shape "ct.same.put" ["t", "x", "n", "i"] [] (put_makes (e, e))
      val same_here = shape "ct.same.here" ["t", "x", "n"] [] (put_makes (same_as (n, x), same_as (n, t)))
      val same_name = shape "ct.same.name" ["t", "x", "i"] [] (put_makes (same_as (x, i), same_as (t, i)))
      val class_formula = shape "ct.class.formula" ["n", "i", "p"] [is_formula p] (formulas [c, body_of c])
      val class_free = shape "ct.class.free" ["x", "n", "i", "p"] [not_free (x, p)] [not_free (x, c)]
      val class_free0 = shape "ct.class.free0" ["n", "i", "p"] [not_free (n0, p)] [not_free (n0, c)]
      val class_put = shape "ct.class.put" ["t", "x", "n", "i", "p", "p'"] (put_makes (p, p')) (put_makes (c, is_class (n, i, p')))
    in
      val shapes : shapes =
        {formula = fn a => (case (form_same a, form_class a) of
             (SOME (n, i), _) => SOME (same_formula, [("n", n), ("i", i)])
           | (_, SOME (n, i, p)) => SOME (class_formula, [("n", n), ("i", i), ("p", p)]) | _ => NONE),
         free = fn (x, a as C (4, _)) => (case (form_same a, form_class a) of
             (SOME (n, i), _) => if x = n0 then NONE else SOME (same_free, [("x", x), ("n", n), ("i", i)])
           | (_, SOME (n, i, p)) => if x = i then NONE else if x = n0 then SOME (class_free0, [("n", n), ("i", i), ("p", p)])
               else SOME (class_free, [("x", x), ("n", n), ("i", i), ("p", p)]) | _ => NONE) | _ => NONE,
         put = fn moved => fn (t, x, a as C (4, _)) => if x = n0 orelse t = n0 then NONE else (case (form_same a, form_class a) of
             (SOME (n, i), _) => if n = x then (if i = x then NONE else SOME (same_name, [("t", t), ("x", x), ("i", i)]))
               else if i = x then SOME (same_here, [("t", t), ("x", x), ("n", n)]) else SOME (same_put, [("t", t), ("x", x), ("n", n), ("i", i)])
           | (_, SOME (n, i, p)) => if x = i orelse x = n orelse t = i then NONE
               else SOME (class_put, [("t", t), ("x", x), ("n", n), ("i", i), ("p", p), ("p'", moved p)]) | _ => NONE) | _ => NONE}
    end
    val {rule, need, use} = forms_with shapes
    (* p is one of the assumptions l *)
    fun assumed l p = rule 35 [("p", p), ("l", l)]

    (* ---- steps of a proof from the list l ---- *)
    fun mp l (p, q) = rule 36 [("l", l), ("p", p), ("q", q)]
    fun lifted l (p, q) = use lift [("l", l), ("p", p), ("q", q)]
    fun followed l (p, q, r) = use follow [("l", l), ("p", p), ("q", q), ("r", r)]
    fun identical l p = use identity [("l", l), ("p", p)]
    fun compose l (p, q) (p', q') = use composed [("l", l), ("p", p), ("q", q), ("p'", p'), ("q'", q')]
    (* its program is a part of its input too: here the one from the library *)
    val itself_part : part =
      let val {name, needs, makes, ...} = itself_spec in {name = name, env = D (X name, D (X "i", X "p")), needs = needs, makes = makes, commands = []} end
    fun itself (x, p) = use itself_part [("i", x), ("p", p)]
    (* from q with p in front of l: (p -> q) from l *)
    fun discharged l (p, q) = rule 38 [("p", p), ("l", l), ("q", q)]
    fun for_all l (x, p) = rule 37 [("l", l), ("i", x), ("p", p)]
    (* from the empty list: from l *)
    fun from_nothing l p = all_steps [need (inside (nil_list, l)), rule 39 [("l", nil_list), ("m", l), ("p", p)]]
    (* from (all x p): p[t/x] *)
    fun instance l (x, p) t script =
      let val p' = moved script (t, x) p
      in all_steps [rule 33 [("l", l), ("i", x), ("j", t), ("p", p), ("q", p')], mp l (all (x, p), p')] script end
    (* p with some i replaced by j, and from l: ((i = j) -> (p -> this)) *)
    fun exchange (i, j) p =
      let fun at a = if a = i then j else a
      in case p of
           C (3, D (a, b)) => member (at a, at b) | C (2, D (p, q)) => to (exchange (i, j) p, exchange (i, j) q)
         | C (4, D (c, p)) => all (c, exchange (i, j) p) | _ => p end
    fun exchanged (i, j) p script =
      let
        val p' = exchange (i, j) p
        val here = [("i", i), ("j", j)]
      in if has (fact StageRules.exchanged [i, j, p, p']) script then script
         else if p = p' then rule 50 (("p", p) :: here) script else
         case (p, p') of
           (C (3, D (a, b)), _) => if a = i andalso b = i then rule 53 here script else if a = i then rule 51 (("c", b) :: here) script else rule 52 (("c", a) :: here) script
         | (C (2, D (p, q)), C (2, D (p', q'))) => all_steps [exchanged (i, j) p, exchanged (i, j) q, rule 54 (("p", p) :: ("q", q) :: ("p'", p') :: ("q'", q') :: here)] script
         | (C (4, D (c, p)), C (4, D (_, p'))) => all_steps [exchanged (i, j) p, rule 55 (("c", c) :: ("p", p) :: ("p'", p') :: here)] script
         | _ => raise Fail "ClassTranslator: exchanged"
      end
    fun leibniz l (i, j) p =
      let val p' = exchange (i, j) p
      in all_steps [exchanged (i, j) p, rule 56 [("l", l), ("i", i), ("j", j), ("k", n0), ("p", p), ("p'", p')], mp l (same_as (i, j), to (p, p'))] end
    (* from (a -> b) and (b -> a): (p -> q), where q is p with b for a *)
    fun replaced l (a, b) p =
      let
        val here = [("l", l), ("a", a), ("b", b)]
        fun new p = if p = a then b else case p of C (2, D (p, q)) => to (new p, new q) | C (4, D (c, p)) => all (c, new p) | _ => p
        fun go p script =
          let val p' = new p
          in if has (fact StageRules.replaced [l, a, b, p, p']) script then script
             else if p = a then rule 46 here script else if p = p' then rule 45 (("p", p) :: here) script else
             case (p, p') of
               (C (2, D (p, q)), C (2, D (p', q'))) => all_steps [go p, go q, rule 47 (("p", p) :: ("q", q) :: ("p'", p') :: ("q'", q') :: here)] script
             | (C (4, D (c, p)), C (4, D (_, p'))) => all_steps [go p, rule 48 (("i", c) :: ("p", p) :: ("p'", p') :: here)] script
             | _ => raise Fail "ClassTranslator: replaced" end
      in all_steps [go p, rule 49 (("p", p) :: ("p'", new p) :: here)] end

    (* ---- parts that the parts for the rules use ---- *)
    fun two_ways l (p, q) = [proves l (to (p, q)), proves l (to (q, p))]
    local
      val [l, x, t, p, q, r, s, p', r', s', n, i, j, k] = List.map X ["l", "x", "t", "p", "q", "r", "s", "p'", "r'", "s'", "n", "i", "j", "k"]
      fun part name xs needs makes steps = #part (class_part name xs needs makes steps)
      val not_not = rule 32 [("l", l), ("p", p)]
    in
      (* from (p and q): p, and q. From p and q: (p and q) *)
      val first = part "ct.first" ["l", "p", "q"] (list l :: formulas [p, q] @ [proves l (conj (p, q))]) [proves l p]
        [rule 30 [("l", l), ("p", bottom), ("q", q)], identical l p, compose l (p, bottom) (p, no q), followed l (no p, to (p, no q), bottom), not_not, mp l (no (no p), p)]
      val second = part "ct.second" ["l", "p", "q"] (list l :: formulas [p, q] @ [proves l (conj (p, q))]) [proves l q]
        [rule 30 [("l", l), ("p", no q), ("q", p)], followed l (no q, to (p, no q), bottom), rule 32 [("l", l), ("p", q)], mp l (no (no q), q)]
      val join = let val a = to (p, no q) in part "ct.join" ["l", "p", "q"] (list l :: formulas [p, q] @ [proves l p, proves l q]) [proves l (conj (p, q))]
        [lifted l (a, p), identical l a, use under [("l", l), ("p", a), ("q", p), ("r", no q)], lifted l (a, q), use under [("l", l), ("p", a), ("q", q), ("r", bottom)]] end
      fun by_part part l (p, q) = use part [("l", l), ("p", p), ("q", q)]
      val (left, right, joined) = (by_part first, by_part second, by_part join)
      (* from (i = j): (j = i) *)
      val turn = part "ct.turned" ["l", "i", "j"] [list l, none_free (n0, l), proves l (same_as (i, j))] [proves l (same_as (j, i))]
        let val (a, b) = (member (n0, i), member (n0, j)) val sides = (to (a, b), to (b, a))
        in [itself (n0, both (a, b)), instance l (n0, both (a, b)) n0, left l sides, right l sides, joined l (to (b, a), to (a, b)), for_all l (n0, both (b, a))] end
      fun turned l (i, j) = use turn [("l", l), ("i", i), ("j", j)]
      (* (p' -> (there is x with p)), where p' is p[t/x] *)
      val some_from = part "ct.some" ["l", "x", "t", "p", "p'"] (list l :: formulas [p, p'] @ [free_for (t, x, p), becomes (t, x, p, p')]) [proves l (to (p', some (x, p)))]
        let val u = all (x, no p)
        in [rule 33 [("l", l), ("i", x), ("j", t), ("p", no p), ("q", no p')], rule 30 [("l", l), ("p", p'), ("q", u)],
            rule 31 [("l", l), ("p", u), ("q", p'), ("r", bottom)], mp l (to (u, no p'), to (to (u, p'), no u)), followed l (p', to (u, p'), no u)] end
      fun some_by l (x, p) t script =
        let val p' = moved script (t, x) p
        in all_steps [use some_from [("l", l), ("x", x), ("t", t), ("p", p), ("p'", p')], mp l (p', some (x, p))] script end
      (* from p: there is x with p *)
      fun some_itself l (x, p) = all_steps [itself (x, p), use some_from [("l", l), ("x", x), ("t", x), ("p", p), ("p'", p)], mp l (p, some (x, p))]
      (* from (p -> r): ((there is x with p) -> r), if x is not free in r and l *)
      val from_some = part "ct.from" ["l", "x", "p", "r"] (list l :: formulas [p, r] @ [not_free (x, r), none_free (x, l), proves l (to (p, r))]) [proves l (to (some (x, p), r))]
        let val (a, b) = (no r, no p)
        in [identical l bottom, compose l (r, bottom) (p, bottom), for_all l (x, to (a, b)), rule 34 [("l", l), ("i", x), ("p", a), ("q", b)],
            mp l (all (x, to (a, b)), to (a, all (x, b))), compose l (all (x, b), bottom) (a, bottom), rule 32 [("l", l), ("p", r)], followed l (some (x, p), no a, r)] end
      fun eliminated l (x, p) r = use from_some [("l", l), ("x", x), ("p", p), ("r", r)]
      (* from a proof of r from p in front of l: from (there is x with p) and l *)
      fun given_some l (x, p) r = all_steps [discharged l (p, r), eliminated l (x, p) r, mp l (some (x, p), r)]
      (* (x = x) *)
      val reflexive = part "ct.same" ["l", "x"] [list l] [proves l (same_as (x, x))]
        let val a = member (n0, x)
        in [identical nil_list a, joined nil_list (to (a, a), to (a, a)), for_all nil_list (n0, both (a, a)), from_nothing l (same_as (x, x))] end
      fun itself_same l x = use reflexive [("l", l), ("x", x)]
      (* from (r iff r') and (s iff s'), if n1 and n2 are not free in l: (atom (r, s) -> atom (r', s')) *)
      val atom_changed = part "ct.atom" ["l", "r", "s", "r'", "s'"]
        (list l :: formulas [r, s, r', s'] @ [none_free (n1, l), none_free (n2, l)] @ two_ways l (r, r') @ two_ways l (s, s')) [proves l (to (atom (r, s), atom (r', s')))]
        [replaced l (s, s') (atom (r, s)), replaced l (r, r') (atom (r, s')), followed l (atom (r, s), atom (r, s'), atom (r', s'))]
      fun changed l (r, r') (s, s') =
        let fun one (r, r') (s, s') = use atom_changed [("l", l), ("r", r), ("s", s), ("r'", r'), ("s'", s')] in all_steps [one (r, r') (s, s'), one (r', r) (s', s)] end
      (* from "n is {i | p}": ((i in n) iff (i is a set and p)), as two implications *)
      val at_part = part "ct.at" ["l", "n", "i", "p"] [list l, is_formula p, proves l (is_class (n, i, p))] (two_ways l (member (i, n), conj (is_set i, p)))
        let val (a, b) = (member (i, n), conj (is_set i, p))
        in [itself (i, both (a, b)), instance l (i, both (a, b)) i, left l (to (a, b), to (b, a)), right l (to (a, b), to (b, a))] end
      fun at_i l (n, i, p) = use at_part [("l", l), ("n", n), ("i", i), ("p", p)]
      val p_facts = is_formula p :: List.map (fn n => not_free (n, p)) [n0, n1, n2, n3]
      (* there is a class n that is {i | p} *)
      fun class_exists l (n, i, p) = [rule 42 [("a", n), ("i", i), ("k", n0), ("p", p)], rule 40 [("l", l), ("p", some (n, is_class (n, i, p)))]]
      (* from "n3 is {i | p}": ((n = n3) iff (n is {i | p})) *)
      val links =
        let
          val (t3, tn, e) = (is_class (n3, i, p), is_class (n, i, p), same_as (n, n3))
          val l = cons (t3, nil_list) val (one, two) = (cons (e, l), cons (tn, l))
          val (in_n, in_3, x) = (member (i, n), member (i, n3), conj (is_set i, p))
        in part "ct.links" ["n", "i", "p"] (p_facts @ [not_free (n, p)]) (two_ways l (e, tn))
          [assumed one e, assumed one t3, turned one (n, n3), leibniz one (n3, n) t3, mp one (t3, tn), discharged l (e, tn), assumed two tn, assumed two t3,
           at_i two (n, i, p), at_i two (n3, i, p), followed two (in_n, x, in_3), followed two (in_3, x, in_n), joined two (to (in_n, in_3), to (in_3, in_n)),
           for_all two (i, both (in_n, in_3)), instance two (i, both (in_n, in_3)) n0, for_all two (n0, both (member (n0, n), member (n0, n3))), discharged l (tn, e)] end
      fun linked n (i, p) = use links [("n", n), ("i", i), ("p", p)]
      (* ((i in j) iff its translation), for letters i and j *)
      val letters_atom =
        let
          val (a, e1, e2) = (member (i, j), same_as (n1, i), same_as (n2, j))
          val l = cons (a, nil_list)
          val (b1, b2) = (conj (e1, in_second (n1, e2)), conj (e2, member (n1, n2)))
          val l1 = cons (b1, nil_list) val l2 = cons (b2, l1)
        in part "ct.letters" ["i", "j"] [] (two_ways nil_list (a, atom (e1, e2)))
          [assumed l a, itself_same l i, itself_same l j, joined l (same_as (j, j), a), some_by l (n2, conj (e2, member (i, n2))) j,
           joined l (same_as (i, i), in_second (i, e2)), some_by l (n1, b1) i, discharged nil_list (a, atom (e1, e2)),
           assumed l2 b1, assumed l2 b2, left l2 (e1, in_second (n1, e2)), left l2 (e2, member (n1, n2)), right l2 (e2, member (n1, n2)),
           leibniz l2 (n1, i) (member (n1, n2)), mp l2 (member (n1, n2), member (i, n2)), leibniz l2 (n2, j) (member (i, n2)), mp l2 (member (i, n2), a),
           assumed l1 b1, right l1 (e1, in_second (n1, e2)), given_some l1 (n2, b2) a, discharged nil_list (b1, a), eliminated nil_list (n1, b1) a] end
      fun for_letters (i, j) = use letters_atom [("i", i), ("j", j)]
      (* the law of class terms, from no assumptions, with n0 for k: from the atom to "i is a set, and p", and back *)
      fun law_atom (i, p) = atom (same_as (n1, i), is_class (n2, i, p))
      val (e, c, a, x, i_is) = (same_as (n1, i), is_class (n2, i, p), member (n1, n2), member (i, n2), conj (is_set i, p))
      val (law_1, law_2) = (conj (e, in_second (n1, c)), conj (c, a))
      val from_class = part "ct.law1" ["i", "p"] p_facts [proves nil_list (to (law_atom (i, p), i_is))]
        let val l1 = cons (law_1, nil_list) val l2 = cons (law_2, l1)
        in [assumed l2 law_1, assumed l2 law_2, left l2 (e, in_second (n1, c)), left l2 (c, a), right l2 (c, a), leibniz l2 (n1, i) a, mp l2 (a, x), at_i l2 (n2, i, p),
            mp l2 (x, i_is), assumed l1 law_1, right l1 (e, in_second (n1, c)), given_some l1 (n2, law_2) i_is,
            discharged nil_list (law_1, i_is), eliminated nil_list (n1, law_1) i_is] end
      val to_class = part "ct.law2" ["i", "p"] p_facts [proves nil_list (to (i_is, law_atom (i, p)))]
        let val l0 = cons (i_is, nil_list) val l1 = cons (e, l0) val l2 = cons (c, l1)
        in [assumed l2 c, assumed l2 e, assumed l2 i_is, at_i l2 (n2, i, p), mp l2 (i_is, x), turned l2 (n1, i), leibniz l2 (i, n1) x, mp l2 (x, a),
            joined l2 (c, a), some_itself l2 (n2, law_2), joined l2 (e, in_second (n1, c)), some_itself l2 (n1, law_1)] @ class_exists l1 (n2, i, p) @
           [given_some l1 (n2, c) (law_atom (i, p)), itself_same l0 i, some_by l0 (n1, e) i, given_some l0 (n1, e) (law_atom (i, p)), discharged nil_list (i_is, law_atom (i, p))] end
      (* ((there is x with (i in x)) -> (there is y with (i in y))) *)
      val (x, y) = (X "x", X "y")
      val rename = part "ct.rename" ["i", "x", "y"] [] [proves nil_list (to (some (x, member (i, x)), some (y, member (i, y))))]
        let val (a, result) = (member (i, x), some (y, member (i, y))) val l = cons (a, nil_list)
        in [assumed l a, some_by l (y, member (i, y)) x, discharged nil_list (a, result), eliminated nil_list (x, a) result] end
      (* "i is a set" and its translation *)
      fun k_set (i, k) = some (k, atom (same_as (n1, i), same_as (n2, k)))
      val sets_same = part "ct.set" ["i", "k"] [] (two_ways nil_list (is_set i, k_set (i, k)))
        let
          fun renamed (x, y) = use rename [("i", i), ("x", x), ("y", y)]
          fun inner (a, b) = [compose nil_list (b, bottom) (a, bottom), use monotone [("l", nil_list), ("i", k), ("p", no b), ("q", no a)],
            compose nil_list (all (k, no a), bottom) (all (k, no b), bottom)]
          val (a, b) = (member (i, k), atom (same_as (n1, i), same_as (n2, k)))
        in [identical nil_list bottom, for_letters (i, k), renamed (n0, k), renamed (k, n0)] @ inner (a, b) @ inner (b, a) @
           [followed nil_list (is_set i, some (k, a), k_set (i, k)), followed nil_list (k_set (i, k), some (k, a), is_set i)] end
    end

    val (i, j, k) = (letter "i", letter "j", letter "k")
    (* ---- the translations of the patterns in the rules. A variable has a name for each of its translations: p0 for the formula p, and a1, a2,
       a3 for the term a with the names n1, n2, n3. pi, a1i, a2i and a3i are the same after n3 was put for the letter i ---- *)
    datatype put = Plain | Put
    fun of_formula put a =
      case a of
        X p => X (p ^ (case put of Plain => "0" | Put => "i"))
      | C (0, _) => a
      | C (2, D (p, q)) => to (of_formula put p, of_formula put q)
      | C (3, D (a, b)) => atom (of_term put 1 a, of_term put 2 b)
      | C (4, D (c, p)) => all (c, of_formula (if c = i then Plain else put) p)
      | _ => raise Fail "ClassTranslator: of_formula"
    and of_term put n a =
      case a of
        X a => X (a ^ Int.toString n ^ (case put of Plain => "" | Put => "i"))
      | C (1, _) => same_as (new_name n, if put = Put andalso a = i then n3 else a)
      | C (7, D (c, p)) => is_class (new_name n, c, of_formula (if c = i then Plain else put) p)
      | _ => raise Fail "ClassTranslator: of_term"
    fun of_list l =
      case l of X l => X (l ^ "0") | C (5, _) => l | C (6, D (p, l)) => cons (of_formula Plain p, of_list l) | _ => raise Fail "ClassTranslator: of_list"
    (* the values: a program, and its input (the letter that n3 is put for, or n0, a name, the formula or the term) *)
    val (tr_name, list_name) = ("ct.translation", "ct.list")
    fun value_of name =
      let
        val put = String.isSuffix "i" name andalso size name > 1
        val rest = if put then String.substring (name, 0, size name - 1) else name
        val last = String.sub (rest, size rest - 1)
        fun it (x, n) = SOME (tr_name, D (if put then i else n0, D (new_name n, X x)))
        fun x () = String.substring (rest, 0, size rest - 1)
      in if last = #"0" then (if x () = "l" orelse x () = "m" then SOME (list_name, X (x ())) else it (x (), 1))
         else if Char.isDigit last then it (x (), ord last - ord #"0")
         else if put then it (rest, 1) else NONE end

    (* ---- what a fact of Stage04 says about the translations ---- *)
    val (names4, two) = ([n0, n1, n2, n3], [1, 2])
    fun put_facts i (p, p') = [is_formula p, is_formula p', not_free (n3, p), free_for (n3, i, p), becomes (n3, i, p, p')]
    fun facts_of a =
      case a of
        C (12, p) => let val p' = of_formula Plain p in formulas [p, p'] @ two_ways nil_list (p, p') end
      | C (13, D (C (0, _), p)) => let val p = of_formula Plain p in is_formula p :: List.map (fn n => not_free (n, p)) names4 end
      | C (13, D (_, a)) =>
          let
            val t3 = of_term Plain 3 a
            fun one n = is_formula (of_term Plain n a) ::
              List.mapPartial (fn m => if m = new_name n then NONE else SOME (not_free (m, of_term Plain n a))) names4
          in concat_map one [1, 2, 3] @ [proves nil_list (some (n3, t3))] @
             concat_map (fn n => two_ways (cons (t3, nil_list)) (same_as (new_name n, n3), of_term Plain n a)) two end
      | C (14, D (i, D (C (0, _), p))) => let val p = of_formula Plain p in not_free (i, p) :: put_facts i (p, p) end
      | C (14, D (i, D (_, a))) => List.map (fn n => not_free (i, of_term Plain n a)) [1, 2, 3] @
          concat_map (fn n => let val a = of_term Plain n a in put_facts i (a, a) end) two
      | C (15, D (t, D (i, D (kind, D (x, y))))) =>
          let
            val t3 = of_term Plain 3 t
            fun one (p, p', q) = put_facts i (p, p') @ [is_formula q, not_free (n3, q)] @ two_ways (cons (t3, nil_list)) (p', q)
          in is_formula t3 :: proves nil_list (some (n3, t3)) :: (case kind of
               C (0, _) => one (of_formula Plain x, of_formula Put x, of_formula Plain y)
             | _ => concat_map (fn n => one (of_term Plain n x, of_term Put n x, of_term Plain n y)) two) end
      | C (16, l) => [list (of_list l)]
      | C (17, D (p, l)) => [occurs (of_formula Plain p, of_list l), is_formula (of_formula Plain p), list (of_list l)]
      | C (18, D (i, l)) => [none_free (i, of_list l)]
      | C (19, D (l, m)) => [inside (of_list l, of_list m)]
      | C (20, D (l, p)) => [proves (of_list l) (of_formula Plain p), is_formula (of_formula Plain p)]
      | _ => [a]

    (* ---- the parts for the rules. In some rules there are two cases: if a condition holds, a variable has a certain value ---- *)
    type rule_part = {number : int, when : (pattern * pattern) option, part : class_part}
    fun part_name k = "ct.rule" ^ Int.toString k
    fun for_rule k found when suffix steps : rule_part =
      let
        val {premises, result, ...} = List.nth (StageRules.stage04_rules, k) : rule
        fun all ps = distinct (concat_map (facts_of o put_values found) ps)
        (* the letter i is absent in p, so p stays the same if n3 is put for i *)
        val same = if k <> 75 then (fn a => a) else put_values [("pi", X "p0"), ("p1i", X "p1"), ("p2i", X "p2")]
        val (needs, makes) = (all premises, List.map same (all [result]))
      in {number = k, when = when, part = class_part (part_name k ^ suffix) (variables_of (needs @ makes)) needs makes (steps @ List.map need makes)} end
    fun simple k steps = for_rule k [] NONE "" steps
    val t3_list = cons (X "t3", nil_list)
    val (p0, q0, pi, qi, l0, m0) = (X "p0", X "q0", X "pi", X "qi", X "l0", X "m0")
    fun known_formula p ({known, commands} : script) : script =
      {known = is_formula p :: known, commands = Through (self_name, D (X self_name, D (p, p))) :: commands}
    val rule_parts =
      let
        fun each f = concat_map f two
        fun change (p, q) f = [replaced t3_list (p, q) (f p), replaced t3_list (q, p) (f q)]
        fun change_all l i (p, q) = use monotone [("l", l), ("i", i), ("p", p), ("q", q)]
      in
        [simple 57 [identical nil_list bottom],
         simple 58 [for_letters (i, j)],
         simple 59 [compose nil_list (X "p", X "q") (p0, q0), compose nil_list (p0, q0) (X "p", X "q")],
         simple 60 [change_all nil_list i (X "p", p0), change_all nil_list i (p0, X "p")]] @
        List.map (fn k => simple k []) [61, 62, 63, 64] @
        [simple 65
           let val t3 = same_as (n3, i) val l = cons (t3, nil_list)
           in [itself_same nil_list i, some_by nil_list (n3, t3) i, assumed l t3, turned l (n3, i)] @
              each (fn n => let val n = new_name n in [leibniz l (n3, i) (same_as (n, n3)), leibniz l (i, n3) (same_as (n, i))] end) end,
         simple 66 (class_exists nil_list (n3, i, p0) @ [linked n1 (i, p0), linked n2 (i, p0)])] @
        List.map (fn k => simple k []) [67, 68, 69, 70, 72, 73] @
        concat_map (fn k => [for_rule k [("j", X "i")] (SOME (X "j", X "i")) ".same" [], simple k []]) [71, 74] @
        [for_rule 75 [("k", bottom)] (SOME (X "k", bottom)) ".formula" [identical t3_list p0],
         for_rule 75 [("k", nil_list)] NONE "" (each (fn n => [identical t3_list (of_term Plain n (X "p"))])),
         simple 76 [],
         simple 77 [changed t3_list (X "a1i", X "a'1") (X "b2i", X "b'2")],
         simple 78 [compose t3_list (pi, qi) (X "p'0", X "q'0"), compose t3_list (X "p'0", X "q'0") (pi, qi)],
         simple 79 (change (pi, X "p'0") (fn p => all (j, p))),
         simple 80 (each (fn n => change (pi, X "p'0") (fn p => is_class (new_name n, j, p))))] @
        List.map (fn k => simple k []) [81, 82, 83, 84, 85, 86, 87] @
        [simple 88 [rule 29 [("p", p0), ("l", l0), ("m", m0)]],
         simple 89 [mp nil_list (X "p", p0), from_nothing l0 p0],
         simple 90 [rule 30 [("l", l0), ("p", p0), ("q", q0)]], simple 91 [rule 31 [("l", l0), ("p", p0), ("q", q0), ("r", X "r0")]],
         simple 92 [rule 32 [("l", l0), ("p", p0)]],
         simple 93
           let val (t, u, r) = (X "a3", all (i, p0), to (all (i, p0), q0)) val l = cons (t, nil_list)
           in [rule 33 [("l", l), ("i", i), ("j", n3), ("p", p0), ("q", pi)], followed l (u, pi, q0), discharged nil_list (t, r),
               eliminated nil_list (n3, t) r, mp nil_list (some (n3, t), r), from_nothing l0 r] end,
         simple 94 [rule 34 [("l", l0), ("i", i), ("p", p0), ("q", q0)]],
         simple 95
           let val (s, s') = (is_set i, k_set (i, k))
               val (atom, i_is, k_is, values) = (law_atom (i, p0), conj (s, p0), conj (s', p0), [("i", i), ("p", p0)])
           in [use from_class values, use to_class values, use sets_same [("i", i), ("k", k)], replaced nil_list (s, s') i_is, replaced nil_list (s', s) k_is,
               followed nil_list (atom, i_is, k_is), followed nil_list (k_is, i_is, atom), joined nil_list (to (atom, k_is), to (k_is, atom)),
               from_nothing l0 (both (atom, k_is))] end,
         simple 96 [rule 35 [("p", p0), ("l", l0)]],
         simple 97 [known_formula q0, mp l0 (p0, q0)],
         simple 98 [rule 37 [("l", l0), ("i", i), ("p", p0)]],
         simple 99 [rule 38 [("p", p0), ("l", l0), ("q", q0)]],
         simple 100 [rule 39 [("l", l0), ("m", m0), ("p", p0)]]]
      end

    (* ---- the translation of a formula or a term: input (itself, (j, (n, x))). For a formula, n is n1. If j is a letter, n3 is put for it; if
       j is n0, nothing is put for a letter ---- *)
    val translation_program =
      let
        val (self, j, n, x) = (Fst, Seq (Snd, Fst), Seq (Snd, Seq (Snd, Fst)), Seq (Snd, Seq (Snd, Snd)))
        val (one, two) = (left_of x, right_of x)           (* the parts of x *)
        fun again (j, n, x) = Seq (Both (self, Both (self, Both (j, Both (n, x)))), Go)
        fun name n = filled (X "") n
        fun under c p = again (If (c, j, name n0, j), name n1, p)
        (* patterns, with programs for their variables *)
        fun built values a = case a of X y => #2 (valOf (List.find (fn (z, _) => y = z) values))
          | K t => Const t | D (a, b) => Both (built values a, built values b) | C (n, a) => Both (Const (number n), built values a)
        val [p, q, r, s] = List.map X ["p", "q", "r", "s"]
        val n_is = same_as (X "n", X "x")
        fun is k (yes, no) = If (kind_of x, Const (number k), yes, no)
      in is 1 (built [("n", n), ("x", If (x, j, name n3, x))] n_is,
         is 3 (built [("r", again (j, name n1, one)), ("s", again (j, name n2, two))] (atom (r, s)),
         is 2 (built [("p", again (j, name n1, one)), ("q", again (j, name n1, two))] (to (p, q)),
         is 4 (built [("x", one), ("p", under one two)] (all (X "x", p)),
         is 7 (built [("n", n), ("x", one), ("p", under one two)] (is_class (X "n", X "x", p)), Const (tree_term (Pair_tree (Number 0, Nothing)))))))) end
    fun call_translation env (j, n, x) = Seq (filled env (D (K (Variable tr_name), D (j, D (n, x)))), Any (Variable tr_name))
    (* the translations of the formulas in a list: input (itself, l) *)
    val list_program =
      let val (self, l) = (Fst, Snd)
          val (head, tail) = (Seq (l, Seq (Snd, Fst)), Seq (l, Seq (Snd, Snd)))
          val translated = Seq (Both (Const (Variable tr_name), Both (filled (X "") n0, Both (filled (X "") n1, head))), Any (Variable tr_name))
      in If (l, Const Nil, Const Nil, Both (Const (number 6), Both (translated, again (self, tail)))) end


    (* ---- one step ((digits, values), s), where s are the translated steps so far. The digits are those of the rules of Stage04, the highest first.
       [WHY] There is one more than for the rules of Stage03. For the old rules it is 0 and is left out ---- *)
    val width4 = CheckerNames.width StageRules.stage04_rules
    fun digits4 k = tree_term (digits_tree (digits width4 k))
    val first_new = List.length StageRules.stage03_rules
    fun values_of_rule k = tuple (List.map X (#variables (List.nth (StageRules.stage04_rules, k) : rule)))
    (* the program for a new rule: input ((library, values), s) *)
    fun rule_env k = D (library, values_of_rule k)
    fun rule_command ({part = {part = {name, env, ...}, ...}, ...} : rule_part) =
      Computed (List.mapPartial (fn x => Option.map (fn (f, a) => (x, f, a)) (value_of x)) (List.filter (not o is_program) (variables_of [env])), name, env)
    fun rule_program (rule as {number, when, ...} : rule_part) no =
      let val env = rule_env number
          val yes = command_program env (rule_command rule)
      in case when of NONE => yes | SOME (a, b) => If (filled env a, filled env b, yes, no) end
    fun parts_for k = List.filter (fn {number, ...} : rule_part => number = k) rule_parts
    val new_rules = List.tabulate (List.length StageRules.stage04_rules - first_new, fn n => first_new + n)
    fun step_name k = "ct.step" ^ Int.toString k
    fun new_rule_program k = List.foldr (fn (rule, no) => rule_program rule no) Snd (parts_for k)
    (* [WHY] The library is a large term, so it is written only once, before the program looks for the rule *)
    val step_named =
      let
        val (digits, step, rest) = (Fst, Seq (Snd, Fst), Seq (Snd, Snd))         (* step: (library, values) *)
        val copy = Both (Const (number 6), Both (Both (Seq (digits, Snd), Seq (step, Snd)), rest))
        fun is (k, no) = If (digits, Const (digits4 k), Seq (Snd, Any (Variable (step_name k))), no)
      in Seq (Both (Seq (Fst, Fst), Both (Both (Const (Variable library_name), Seq (Fst, Snd)), Snd)), List.foldr is copy new_rules) end
    (* the whole program: input (p, s), for a formula p without class terms and a proof s in Stage04 that proves p from no assumptions, and proves
       that p is such a formula. The last step takes p from its translation, which is equivalent *)
    val last_env = D (X "p", X "p0")
    val last_command =                                     (* modus ponens: from p0 and (p0 -> p) *)
      let val values = [("l", nil_list), ("p", X "p0"), ("q", X "p")]
          val {variables, ...} = List.nth (StageRules.stage03_rules, 36) : rule
      in Step (36, List.map (fn x => #2 (valOf (List.find (fn (y, _) => x = y) values))) variables) end
    fun translator_with loop = Seq (Both (Both (Fst, call_translation (X "p") (n0, n1, X "p")), Seq (Snd, start loop)), command_program last_env last_command)

    (* ---- the programs without names ---- *)
    val class_parts = List.rev (!made)                     (* in this order: each uses only those before it *)
    val basic_parts = Translator.basic_parts
    val library_parts = List.filter (fn {part, ...} : class_part => List.exists (fn x => x = #name part) library_names) class_parts
    val names =
      let
        fun add ((name, program), names) = (name, named names program) :: names
        fun of_part ({layers, ...} : class_part) = List.map (fn p => (#name p, program_of p)) layers
        val old = List.filter (fn (x, _) => x <> replace_name) Translator.names
        val names = List.foldl add old (concat_map of_part class_parts @ [(tr_name, translation_program), (list_name, list_program)])
        fun trees a = case a of D (a, b) => Pair_tree (trees a, trees b) | X x => Program (#2 (valOf (List.find (fn (y, _) => x = y) names))) | _ => raise Fail "ClassTranslator: trees"
        val library = trees library
      in {library = library, all = (library_name, Any (tree_term library)) :: List.foldl add names (List.map (fn k => (step_name k, new_rule_program k)) new_rules)} end
    val (library_tree, names) = (#library names, #all names)
    val library_term = tree_term library_tree
    val translate_step = named names step_named
    val translate_loop = Translator.translate_loop translate_step
    val translator = named names (translator_with (coded translate_loop))
  end
end;
