(* theory_chain/SetTheory/translator.ML: a program that turns proofs in Stage02 into proofs in Stage01. Load makes stage_checkers.ML.
   Definitions only: the program does what it should by translator_correct.ML. This is the first part of 4.1 in ../STEPS.txt.

   A proof is a list of steps for the checker of checker.ML, the last step first. The rules of Stage02 are those of Stage01 with the
   same numbers, and five more: 45 to 48 say what is x with some a replaced by b, and 49 is the rule of replacement. The program copies
   the steps with the old rules and leaves out 45 to 48. For 49 it looks only at the formulas x and y, not at the steps that were left
   out, and writes a proof of (x -> y) and of (y -> x) by recursion over them. *)
structure Translator =
struct
  local
    open Terms Names CodeNames ProgramNames CheckerNames
  in
    (* ---- programs that write steps. The input is (e, s): e has the form of the pattern env, and s is the list of the steps so
       far. The result is s with more steps in front ---- *)
    datatype command = Step of int * pattern list          (* one step: the number of the rule, the values of its variables *)
      | Call of prog * pattern                             (* the program, for the input (pattern, the steps so far) *)
      | Through of string * pattern                        (* the same, but the program is the value of this variable of env *)
      | Computed of (string * string * pattern) list * string * pattern    (* the program with this name, for the pattern. (x, f, p) in the list: the
           variable x of the pattern is not in env. It is the result of the program f for the input (f, p) *)
      | Again of string * pattern                          (* f, for the input ((f, pattern), the steps so far). env has the variable f *)
    (* the first place of a pattern in env, and of those the one with the shortest way *)
    fun place_of env pattern =
      let
        fun length p = case p of Seq (a, b) => length a + length b | _ => 1
        fun find here p =
          if p = pattern then SOME here else
          case p of
            C (_, a) => find (Seq (here, Snd)) a
          | D (a, b) => (case (find (Seq (here, Fst)) a, find (Seq (here, Snd)) b) of
                (SOME p, SOME q) => SOME (if length q < length p then q else p) | (SOME p, NONE) => SOME p | (NONE, q) => q)
          | _ => NONE
      in find Fst env end
    fun place_in env x = case place_of env (X x) of SOME p => p | NONE => raise Fail ("Translator: no value for " ^ x)
    (* [WHY] The programs are large terms. So what is in env as a whole is taken from there, and is not put together again *)
    fun filled env pattern =
      case pattern of
        K t => Const t
      | C (_, K No_parts) => Const (value pattern)
      | _ => (case place_of env pattern of
            SOME p => p
          | NONE => (case pattern of
                D (a, b) => Both (filled env a, filled env b) | C (n, a) => Both (Const (number n), filled env a)
              | _ => raise Fail "Translator: no value for a variable"))
    val width = width StageRules.stage02_rules             (* also for Stage01 *)
    fun digits_term k = tree_term (digits_tree (digits width k))
    val none = K No_parts
    fun tuple [] = none | tuple [t] = t | tuple (t :: ts) = D (t, tuple ts)
    fun command_program env command =
      case command of
        Step (k, values) => Both (Const (number 6), Both (Both (Const (digits_term k), filled env (tuple values)), Snd))
      | Call (Any f, D (K c, a)) =>
          if c <> f then Seq (Both (filled env (D (K c, a)), Snd), Any f) else
          (* [WHY] a program that calls itself is a part of its input too. It is a large term, so it is written only once *)
          Seq (Both (Const f, Both (filled env a, Snd)), Seq (Both (Fst, Both (Both (Fst, Seq (Snd, Fst)), Seq (Snd, Snd))), Go))
      | Call (f, pattern) => Seq (Both (filled env pattern, Snd), f)
      | Through (f, pattern) => Seq (Both (place_in env f, Both (filled env pattern, Snd)), Go)
      | Again (f, pattern) => let val self = place_in env f in Seq (Both (self, Both (Both (self, filled env pattern), Snd)), Go) end
      | Computed (values, f, pattern) =>
          let
            fun fill a = case a of
                X x => (case List.find (fn (y, _, _) => x = y) values of
                    SOME (_, g, p) => (case place_of env (X g) of
                        SOME g => Seq (Both (g, Both (g, filled env p)), Go)          (* env has the program g *)
                      | NONE => Seq (filled env (D (K (Variable g), p)), Any (Variable g)))
                  | NONE => place_in env x)
              | K t => Const t
              | _ => (case place_of env a of SOME p => p | NONE => (case a of
                    D (a, b) => Both (fill a, fill b) | C (n, a) => Both (Const (number n), fill a) | _ => raise Fail "Translator: Computed"))
          in Seq (Both (fill pattern, Snd), Any (Variable f)) end
    fun writer env commands =
      case commands of
        [] => Snd
      | [c] => command_program env c
      | c :: cs => Seq (Both (Fst, command_program env c), writer env cs)

    (* ---- small proofs: the commands for them. known: the facts that are there before. The facts that something is a formula are
       added where a rule needs them ---- *)
    val bottom = C (0, none)
    fun to (p, q) = C (2, D (p, q)) fun all (i, p) = C (4, D (i, p))
    fun fact n ts = C (n, tuple ts)
    fun is_formula p = fact StageRules.formula [p]
    fun proves l p = fact StageRules.proved [l, p]
    fun put values pattern =
      case pattern of
        X x => (case List.find (fn (y, _) => x = y) values of SOME (_, a) => a | NONE => raise Fail ("Translator: the variable " ^ x ^ " of a rule"))
      | K _ => pattern | D (a, b) => D (put values a, put values b) | C (n, a) => C (n, put values a)
    type script = {known : pattern list, commands : command list}       (* the commands: the last first *)
    fun has p ({known, ...} : script) = List.exists (fn q => p = q) known
    fun rule_of rules k values (script : script) : script =
      let
        val {variables, premises, result, ...} = List.nth (rules, k) : rule
        val (premises, result) = (List.map (put values) premises, put values result)
        fun need (p, script) =
          if has p script then script
          else case p of C (0, q) => formula q script | _ => raise Fail ("Translator: a premise of the rule " ^ Int.toString k ^ " is not there")
        val {known, commands} = List.foldl need script premises
      in {known = result :: known, commands = Step (k, List.map (put values o X) variables) :: commands} end
    (* the first rules of all stages are the same, so this is for all of them *)
    and formula p script =
      let val rule = rule_of StageRules.stage01_rules in
      if has (is_formula p) script then script
      else case p of
          C (2, D (a, b)) => rule 2 [("p", a), ("q", b)] script
        | C (4, D (i, a)) => rule 3 [("i", i), ("p", a)] script
        | C (3, D (i, j)) => rule 1 [("i", i), ("j", j)] script
        | C (0, _) => rule 0 [] script
        | _ => raise Fail "Translator: not known to be a formula"
      end
    val rule = rule_of StageRules.stage01_rules
    (* a program that writes steps: its name, the form of its input, the facts that must be there, and the new facts *)
    type part = {name : string, env : pattern, needs : pattern list, makes : pattern list, commands : command list}
    fun part name xs needs makes steps : part =
      let
        val {known, commands} = List.foldl (fn (step, script) => step script) {known = needs, commands = []} steps
        val _ = List.app (fn p => if List.exists (fn q => p = q) known then () else raise Fail ("Translator: " ^ name ^ " does not prove all")) makes
      in {name = name, env = tuple (List.map X xs), needs = needs, makes = makes, commands = List.rev commands} end
    (* use the part with these values for the variables of its input. Its program has the name of the part, a variable *)
    fun use_part_by command ({name, env, needs, makes, ...} : part) values script : script =
      let
        fun need (p, script) = if has p script then script
          else case p of C (0, q) => formula q script | _ => raise Fail ("Translator: " ^ name ^ " needs a fact that is not there")
        val {known, commands} = List.foldl need script (List.map (put values) needs)
      in {known = List.map (put values) makes @ known, commands = command (name, put values env) :: commands} end
    val use_part = use_part_by (fn (name, env) => Call (Any (Variable name), env))
    val use_through = use_part_by Through                  (* env must have the variable with the name of the part *)
    local
      val [l, i, p, q, r, p', q'] = List.map X ["l", "i", "p", "q", "r", "p'", "q'"]
      val list = fact StageRules.list [l]
      fun weakening (p, q) = rule 30 [("l", l), ("p", p), ("q", q)]                (* (p -> (q -> p)) *)
      fun frege (p, q, r) = rule 31 [("l", l), ("p", p), ("q", q), ("r", r)]
      fun mp (p, q) = rule 36 [("l", l), ("p", p), ("q", q)]
      fun formulas ps = List.map is_formula ps
    in
      (* from q: (p -> q) *)
      val lift = part "tr.lift" ["l", "p", "q"] (list :: formulas [p, q] @ [proves l q]) [proves l (to (p, q))]
        [weakening (q, p), mp (q, to (p, q))]
      (* from (p -> q) and (p -> (q -> r)): (p -> r) *)
      val under = part "tr.under" ["l", "p", "q", "r"] (list :: formulas [p, q, r] @ [proves l (to (p, q)), proves l (to (p, to (q, r)))])
        [proves l (to (p, r))] [frege (p, q, r), mp (to (p, to (q, r)), to (to (p, q), to (p, r))), mp (to (p, q), to (p, r))]
      fun lifted (p, q) = use_part lift [("l", l), ("p", p), ("q", q)]
      fun mp_under (p, q, r) = use_part under [("l", l), ("p", p), ("q", q), ("r", r)]
      (* from (p -> q) and (q -> r): (p -> r) *)
      val follow = part "tr.follow" ["l", "p", "q", "r"] (list :: formulas [p, q, r] @ [proves l (to (p, q)), proves l (to (q, r))])
        [proves l (to (p, r))] [lifted (p, to (q, r)), mp_under (p, q, r)]
      fun followed (p, q, r) = use_part follow [("l", l), ("p", p), ("q", q), ("r", r)]
      val identity = part "tr.identity" ["l", "p"] [list, is_formula p] [proves l (to (p, p))]
        [weakening (p, to (p, p)), weakening (p, p), mp_under (p, to (p, p), p)]
      (* from (p' -> p) and (q -> q'): ((p -> q) -> (p' -> q')) *)
      val composed = part "tr.composed" ["l", "p", "q", "p'", "q'"] (list :: formulas [p, q, p', q'] @ [proves l (to (p', p)), proves l (to (q, q'))])
        [proves l (to (to (p, q), to (p', q')))]
        let val a = to (p, q)
        in [weakening (a, p'), frege (p', p, q), followed (a, to (p', a), to (to (p', p), to (p', q))), lifted (a, to (p', p)),
            mp_under (a, to (p', p), to (p', q)), lifted (p', to (q, q')), frege (p', q, q'),
            mp (to (p', to (q, q')), to (to (p', q), to (p', q'))), followed (a, to (p', q), to (p', q'))] end
      (* input (self, (i, p)), for a formula p: p is a formula, i is free for i in p, and p[i/i] is p. By recursion over p *)
      val (self_name, replace_name) = ("tr.itself", "tr.replace")
      fun itself_facts p = [is_formula p, fact StageRules.free_for [i, i, p], fact StageRules.becomes [i, i, p, p]]
      val itself_spec : part = {name = self_name, env = D (K (Variable self_name), D (i, p)), needs = [is_formula p], makes = itself_facts p, commands = []}
      fun itself (i', p') = use_part itself_spec [("i", i'), ("p", p')]
      (* from (p -> q), if i is free in no formula of l: ((all i p) -> (all i q)) *)
      val monotone = part "tr.monotone" ["l", "i", "p", "q"]
        (list :: formulas [p, q] @ [fact StageRules.free_in_none [i, l], proves l (to (p, q))]) [proves l (to (all (i, p), all (i, q)))]
        let val (a, inside) = (all (i, p), to (all (i, p), q))
        in [itself (i, p), rule 33 [("l", l), ("i", i), ("j", i), ("p", p), ("q", p)], followed (a, p, q),
            rule 37 [("l", l), ("i", i), ("p", inside)], rule 7 [("i", i), ("p", p)],
            rule 34 [("l", l), ("i", i), ("p", a), ("q", q)], mp (all (i, inside), to (a, all (i, q)))] end
      (* each form of p, or for a member relation each case, with the commands *)
      fun itself_part name form steps : part =
        let
          val {known, commands} = List.foldl (fn (step, script) => step script) {known = [], commands = []} steps
          val _ = if List.all (fn p => List.exists (fn q => p = q) known) (List.map (put [("i", i), ("p", form)]) (itself_facts p)) then () else raise Fail name
        in {name = name, env = D (X self_name, D (i, form)), needs = [], makes = List.map (put [("i", i), ("p", form)]) (itself_facts p), commands = List.rev commands} end
      fun itself_again q ({known, commands} : script) : script =
        {known = List.map (put [("i", i), ("p", q)]) (itself_facts p) @ known, commands = Again (self_name, D (i, q)) :: commands}
      fun member (a, b) = C (3, D (a, b))
      val [a, b, k] = List.map X ["a", "b", "k"]
      fun member_part name (a, b) n values =
        itself_part name (member (a, b)) [rule 1 [("i", a), ("j", b)], rule 10 [("i", i), ("j", i), ("a", a), ("b", b)], rule n ([("i", i), ("j", i)] @ values)]
      val itself_bottom = itself_part "tr.i0" bottom [rule 0 [], rule 9 [("i", i), ("j", i)], rule 14 [("i", i), ("j", i)]]
      val itself_ii = member_part "tr.i1" (i, i) 15 []
      val itself_ib = member_part "tr.i2" (i, b) 16 [("b", b)]
      val itself_ai = member_part "tr.i3" (a, i) 17 [("a", a)]
      val itself_ab = member_part "tr.i4" (a, b) 18 [("a", a), ("b", b)]
      val itself_to = itself_part "tr.i5" (to (p, q)) [itself_again p, itself_again q, rule 2 [("p", p), ("q", q)],
        rule 11 [("i", i), ("j", i), ("p", p), ("q", q)], rule 19 [("i", i), ("j", i), ("p", p), ("q", q), ("p'", p), ("q'", q)]]
      val itself_all_i = itself_part "tr.i6" (all (i, p)) [itself_again p, rule 3 [("i", i), ("p", p)], rule 7 [("i", i), ("p", p)],
        rule 12 [("i", i), ("j", i), ("k", i), ("p", p)], rule 20 [("i", i), ("j", i), ("p", p)]]
      val itself_all_k = itself_part "tr.i7" (all (k, p)) [itself_again p, rule 3 [("i", k), ("p", p)],
        rule 13 [("i", i), ("j", i), ("k", k), ("p", p)], rule 21 [("i", i), ("j", i), ("k", k), ("p", p), ("p'", p)]]
      val itself_parts = [itself_bottom, itself_ii, itself_ib, itself_ai, itself_ab, itself_to, itself_all_i, itself_all_k]

      (* input (self, ((l, (a, b)), (x, y))), where y is x with some a replaced by b, and (a -> b) and (b -> a) are proved: a proof
         of (x -> y) and (y -> x) *)
      val [x, y] = List.map X ["x", "y"]
      val here = D (l, D (a, b))
      fun replace_makes (x, y) = [list, is_formula x, is_formula y, proves l (to (x, y)), proves l (to (y, x))]
      fun replace_part name needs (x, y) steps : part =
        let
          val {known, commands} = List.foldl (fn (step, script) => step script) {known = needs, commands = []} steps
          val _ = if List.all (fn p => List.exists (fn q => p = q) known) (replace_makes (x, y)) then () else raise Fail name
        in {name = name, env = D (X replace_name, D (here, D (x, y))), needs = needs, makes = replace_makes (x, y), commands = List.rev commands} end
      fun replaced (p, p') ({known, commands} : script) : script =
        {known = replace_makes (p, p') @ known, commands = Again (replace_name, D (here, D (p, p'))) :: commands}
      val premises = [proves l (to (a, b)), proves l (to (b, a))]
      (* here nothing says that p is a formula: the program for i and p writes this too, for any i *)
      val replace_same = replace_part "tr.r0" [list] (p, p)
        [fn {known, commands} => {known = is_formula p :: known, commands = Call (Any (Variable self_name), D (K (Variable self_name), D (l, p))) :: commands},
         use_part identity [("l", l), ("p", p)]]
      val replace_here = replace_part "tr.r1" ([list, is_formula a, is_formula b] @ premises) (a, b) []
      fun compose (p, q) (p', q') = use_part composed [("l", l), ("p", p), ("q", q), ("p'", p'), ("q'", q')]
      val replace_to = replace_part "tr.r2" premises (to (p, q), to (p', q')) [replaced (p, p'), replaced (q, q'),
        formula (to (p, q)), formula (to (p', q')), compose (p, q) (p', q'), compose (p', q') (p, q)]
      fun mono (p, q) = use_part monotone [("l", l), ("i", i), ("p", p), ("q", q)]
      val replace_all = replace_part "tr.r3" (fact StageRules.free_in_none [i, l] :: premises) (all (i, p), all (i, p')) [replaced (p, p'),
        formula (all (i, p)), formula (all (i, p')), mono (p, p'), mono (p', p)]
      val replace_parts = [replace_same, replace_here, replace_to, replace_all]
    end
    (* ---- the two programs by recursion. branch: the program of a part, or a name for it ---- *)
    val (first_part, second_part) = (Seq (Fst, Seq (Snd, Fst)), Seq (Fst, Seq (Snd, Snd)))
    fun kind_of p = Seq (p, Fst) fun left_of p = Seq (p, Seq (Snd, Fst)) fun right_of p = Seq (p, Seq (Snd, Snd))
    fun itself_program branch =
      let
        val (i, p) = (first_part, second_part)
        fun is n (yes, no) = If (kind_of p, Const (number n), yes, no)
        val [b0, b1, b2, b3, b4, b5, b6, b7] = List.map branch itself_parts
      in is 0 (b0, is 2 (b5, is 3 (If (left_of p, i, If (right_of p, i, b1, b2), If (right_of p, i, b3, b4)), If (left_of p, i, b6, b7)))) end
    fun replace_program branch =
      let
        val (x, y) = (Seq (second_part, Fst), Seq (second_part, Snd))
        val [b0, b1, b2, b3] = List.map branch replace_parts
      in If (x, y, b0, If (second_part, Seq (first_part, Snd), b1, If (kind_of x, Const (number 2), b2, b3))) end
    (* ---- one step ((digits, values), s), where s are the translated steps so far. The values of rule 49 are (l, (p, (p', (a, b)))) *)
    val step_env = D (X "ds", tuple (List.map X ["l", "p", "p'", "a", "b"]))
    fun step_program digits_of replace =
      let fun is k (yes, no) = If (Seq (Fst, Fst), Const (digits_of k), yes, no)
          val new = D (K replace, D (D (X "l", D (X "a", X "b")), D (X "p", X "p'")))
          val copy = Both (Const (number 6), Input)
      in is 49 (command_program step_env (Call (Any replace, new)), is 45 (Snd, is 46 (Snd, is 47 (Snd, is 48 (Snd, copy))))) end
    (* input (self, steps) *)
    fun translate_loop step = If (Snd, Const Nil, Const Nil, Seq (Both (Seq (Snd, Seq (Snd, Fst)), again (Fst, Seq (Snd, Seq (Snd, Snd)))), step))

    (* ---- the programs without names ---- *)
    val basic_parts = [lift, under, follow, identity, composed, monotone]       (* each uses only those before it, and itself *)
    fun named names prog =
      let
        fun term t = case t of
            Variable x => (case List.find (fn (y, _) => x = y) names of SOME (_, p) => coded p | NONE => t) | _ => t
        fun all prog = case prog of
            Any (Variable x) => (case List.find (fn (y, _) => x = y) names of SOME (_, p) => p | NONE => prog)
          | Const t => Const (term t) | Both (a, b) => Both (all a, all b) | Seq (a, b) => Seq (all a, all b)
          | If (a, b, c, d) => If (all a, all b, all c, all d) | Named p => Named (all p) | _ => prog
      in all prog end
    fun program_of ({env, commands, ...} : part) = writer env commands
    val names =
      let
        val itself = itself_program program_of
        val names = List.foldl (fn (p : part, names) => (#name p, named names (program_of p)) :: names) [(self_name, itself)] basic_parts
      in (replace_name, named names (replace_program program_of)) :: names end
    val translate_step = named names (step_program digits_term (Variable replace_name))
    (* the loop f for the input. f is a large term, so it is written only once *)
    fun start f = Seq (Both (Const f, Input), again (Fst, Snd))
    val translator = start (coded (translate_loop translate_step))
  end
end;
