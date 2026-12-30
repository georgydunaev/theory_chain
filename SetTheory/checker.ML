(* theory_chain/SetTheory/checker.ML: a program that checks proofs, proved in Stage04. Load after proof_lists.ML and programs.ML.
   Untrusted: each step is made by S. This is the third part of 4.2 in ../STEPS.txt.

   A rule here has variables, conditions "a and b are different", premises and a result, all written as patterns. From a list of
   rules an ML program makes one program of programs.ML, the checker. Its input is a list of steps (n, values): use the rule n with
   these values for its variables. Its result is the list of the codes that these steps prove, as in proof_lists.ML, or the empty
   list if a step is wrong. *)
structure CheckerNames =
struct
  local
    open Terms Names Symbols CodeNames QuantifierNames ProgramNames ProofNames
    val v = Variable
  in
    (* a variable of the rule, a fixed set, a pair, or a code with its number and its parts *)
    datatype pattern = X of variable | K of term | D of pattern * pattern | C of int * pattern
    type rule = {variables : variable list, different : (pattern * pattern) list, premises : pattern list, result : pattern}
    fun value (X x) = v x | value (K t) = t | value (D (a, b)) = Ordered (value a, value b) | value (C (n, a)) = Ordered (number n, value a)
    fun rule_clause ({variables, different, premises, result} : rule) : Clauses.clause =
      {variables = variables, side = List.foldr And (Not False) (List.map (Set o v) variables @ List.map (fn (a, b) => Not (Equal (value a, value b))) different),
       premises = List.map value premises, result = value result}

    (* programs, before they are coded. Named p is p, but a proof does not look inside. Any t: any set t, taken as a program *)
    datatype prog = Input | Const of term | Both of prog * prog | Fst | Snd | Seq of prog * prog | If of prog * prog * prog * prog | Go | Named of prog
      | Any of term
    fun coded prog =
      case prog of
        Input => Same_input | Const c => Constant c | Both (a, b) => Two (coded a, coded b) | Fst => First | Snd => Second
      | Seq (a, b) => Then (coded a, coded b) | If (a, b, c, d) => Test (coded a, coded b, coded c, coded d) | Go => Run | Named p => coded p | Any t => t
    fun form prog =
      case prog of
        Input => (0, []) | Const c => (1, [c]) | Both (a, b) => (2, [coded a, coded b]) | Fst => (3, []) | Snd => (4, [])
      | Seq (a, b) => (5, [coded a, coded b]) | If (a, b, c, d) => (6, [coded a, coded b, coded c, coded d]) | Go => (7, []) | Named p => form p
      | Any _ => raise Fail "form"
    (* the result of the program p for the pair of p and the result of a *)
    fun again (self, a) = Seq (Both (self, Both (self, a)), Go)
    val (yes, no) = (number 1, number 0)
    (* input (self, (x, l)): yes, if x occurs in the list l *)
    val look =
      let
        val (self, x, l) = (Fst, Seq (Snd, Fst), Seq (Snd, Snd))
        val (tag, first, rest) = (Seq (l, Fst), Seq (l, Seq (Snd, Fst)), Seq (l, Seq (Snd, Snd)))
      in If (l, Const Nil, Const no, If (tag, Const (number 6), If (first, x, Const yes, again (self, Both (x, rest))), Const no)) end

    (* input ((digits, values), l): the program for one step after the list l. digits: the binary digits of the number of the rule,
       the highest first, as (d1, (d2, ... (dn, the empty class))). The variables of a rule are in values as (x1, (x2, ... xn)) *)
    val (rule_digits, rule_values, before_it) = (Seq (Fst, Fst), Seq (Fst, Snd), Snd)
    fun place n k = if n = 1 then rule_values
      else let fun down 0 = rule_values | down k = Seq (down (k - 1), Snd) in if k = n - 1 then down k else Seq (down k, Fst) end
    fun position x (y :: ys) = if x = y then 0 else 1 + position x ys | position x [] = raise Fail ("not a variable of the rule: " ^ x)
    fun pattern_program xs a =
      case a of
        X x => place (List.length xs) (position x xs) | K t => Const t
      | D (a, b) => Both (pattern_program xs a, pattern_program xs b) | C (n, a) => Both (Const (number n), pattern_program xs a)
    (* lookup: the program look, or a variable for it *)
    fun rule_program_with lookup ({variables = xs, different, premises, result} : rule) =
      let
        val last = Both (Const (number 6), Both (pattern_program xs result, before_it))
        fun premise (a, next) = If (again (Const lookup, Both (pattern_program xs a, before_it)), Const yes, next, Const Nil)
        fun two ((a, b), next) = If (pattern_program xs a, pattern_program xs b, Const Nil, next)
      in List.foldr two (List.foldr premise last premises) different end
    val rule_program = rule_program_with (coded look)
    (* so many digits are enough for the rules, and the digits of n *)
    fun width rules = let fun w n = if n <= 1 then 0 else 1 + w ((n + 1) div 2) in w (List.length rules) end
    fun digits 0 _ = []
      | digits w n = let val half = List.foldl (op * ) 1 (List.tabulate (w - 1, fn _ => 2)) in n div half :: digits (w - 1) (n mod half) end
    (* the program for all rules asks for one digit after the other. Choice (w, a, b): a if the digit number w is 0, or else b *)
    datatype choices = None | Rule of int * rule | Choice of int * choices * choices
    fun choices rules =
      let
        val w = width rules
        fun all _ [] = None
          | all i rs = if i = w then (case rs of [((n, r), _)] => Rule (n, r) | _ => raise Fail "choices")
              else let val (zero, one) = List.partition (fn (_, ds) => List.nth (ds, i) = 0) rs in Choice (i, all (i + 1) zero, all (i + 1) one) end
      in all 0 (ListPair.zip (ListPair.zip (List.tabulate (List.length rules, fn n => n), rules), List.tabulate (List.length rules, digits w))) end
    fun digit i = let fun rest 0 = rule_digits | rest i = Seq (rest (i - 1), Snd) in Seq (rest i, Fst) end
    fun choose i (a, b) = If (digit i, Const no, a, b)
    fun step_program rules =
      let fun program None = Const Nil | program (Rule (_, r)) = rule_program r | program (Choice (i, a, b)) = choose i (program a, program b)
      in program (choices rules) end
    (* input (self, steps), the last step first *)
    fun loop_with step =
      let val (self, s) = (Fst, Snd)
      in If (s, Const Nil, Const Nil, If (Seq (s, Fst), Const (number 6),
           Seq (Both (Seq (s, Seq (Snd, Fst)), again (self, Seq (s, Seq (Snd, Snd)))), Named step), Const Nil)) end
    fun checker_with step = let val loop = Const (coded (loop_with step)) in again (loop, Input) end
    val loop_program = loop_with o step_program
    val checker = checker_with o step_program

    (* sets that are written out: numbers, the empty class, pairs, programs, and variables for sets *)
    datatype tree = Number of int | Nothing | Pair_tree of tree * tree | Program of prog | Set_tree of term
    fun tree_term t = case t of
        Number n => number n | Nothing => No_parts | Pair_tree (a, b) => Ordered (tree_term a, tree_term b) | Program p => coded p | Set_tree t => t
    val nil_tree = Pair_tree (Number 5, Nothing)
    fun cons_tree (a, l) = Pair_tree (Number 6, Pair_tree (a, l))
    fun list_tree ts = List.foldr cons_tree nil_tree ts
    fun tuple_tree ts = case ts of [] => Nothing | [t] => t | t :: ts => Pair_tree (t, tuple_tree ts)
    fun with_number (n, ts) = Pair_tree (Number n, tuple_tree ts)
    fun digits_tree ds = List.foldr (fn (d, t) => Pair_tree (Number d, t)) Nothing ds
    (* a list of steps: for each the number of the rule and values for its variables. The last step first *)
    fun steps_tree rules steps = list_tree (List.map (fn (n, ts) => Pair_tree (digits_tree (digits (width rules) n), tuple_tree ts)) steps)
  end
end;

functor Checker (structure Before : STAGE03 structure S : STAGE04 where type stage03 = Before.theorem
                 val definitions : Kernel.theorem list) =
struct
  structure P = Programs (structure Before = Before structure S = S val definitions = definitions)
  structure Lists_ = ProofLists (structure Before = Before structure S = S val definitions = definitions)
  open Terms S P.M.H.Tools.Rules P.M Names P.M.H CodeNames QuantifierNames ProgramNames ProofNames CheckerNames P
  val oc = Lists_.oc
  (* ---- to follow a program step by step ---- *)
  (* what is known about a set: only a term, or that it is a pair *)
  datatype known_value = One of term | Pair_of of known_value * known_value
  fun term_of (One t) = t | term_of (Pair_of (a, b)) = Ordered (term_of a, term_of b)
  (* facts: theorems. splits: (t, (a, b), (t = (a, b))) for the terms t that are pairs *)
  type state = {facts : theorem list, splits : (term * (known_value * known_value) * theorem) list}
  fun add ths ({facts, splits} : state) : state = {facts = ths @ facts, splits = splits}
  val count = ref 0
  fun new_name () = (count := !count + 1; "q.v" ^ Int.toString (!count))
  (* the fact p *)
  fun fact ({facts, ...} : state) p = case List.find (fn h => statement h = p) facts of SOME h => h | NONE => by facts p
  fun set_known (state : state) value =
    case value of
      One t => fact state (Set t)
    | Pair_of (a, b) => by [pair_set (term_of a, term_of b), set_known state a, set_known state b] (Set (term_of value))
  (* the program is a set. constants: their theorems *)
  val known_sets = ref ([] : (prog * theorem) list)
  fun prog_set constants (Named p) = prog_set constants p
    | prog_set constants (Any t) = by constants (Set t)
    | prog_set constants prog =
      case List.find (fn (p, _) => p = prog) (!known_sets) of
        SOME (_, th) => th
      | NONE =>
    let
      val inner = case prog of
          Both (a, b) => [a, b] | Seq (a, b) => [a, b] | If (a, b, c, d) => [a, b, c, d] | _ => []
      val known = case prog of Const c => constants | _ => List.map (prog_set constants) inner
        val th = program_set known (form prog)
    in known_sets := (prog, th) :: !known_sets; th end
  (* the facts after a program p that runs no program: from the inner steps only what is about the value t or in splits *)
  fun runs p = case p of
      Go => true | Named _ => true | Any _ => true | Both (a, b) => runs a orelse runs b | Seq (a, b) => runs a orelse runs b
    | If (a, b, c, d) => List.exists runs [a, b, c, d] | _ => false
  fun atoms value = case value of One t => [t] | Pair_of (a, b) => atoms a @ atoms b
  fun after p t (before_p : state) ({facts, splits} : state) : state =
    if runs p then {facts = facts, splits = splits}
    else
      let
        val more = List.take (facts, List.length facts - List.length (#facts before_p))
        val new_splits = List.take (splits, List.length splits - List.length (#splits before_p))
        val about = List.map Set (List.concat (atoms t :: List.map (fn (_, (a, b), _) => atoms a @ atoms b) new_splits))
        fun is_test h = case statement h of Defined _ => true | Implies (Defined _, False) => true | _ => false
      in {facts = List.filter (fn h => is_test h orelse List.exists (fn p => p = statement h) about) more @ #facts before_p, splits = splits} end

  (* goal, from the fact that y is the result of prog for the value x. proof t (y = t) state: a proof of goal, for each way through
     the program *)
  fun follow constants goal prog (x, y) (state : state) (proof : known_value -> theorem -> state -> theorem) =
    let
      val xt = term_of x
      val f = case prog of Any _ => (0, []) | Named _ => (0, []) | _ => form prog     (* the form of these is not used *)
      val sets = set_known state x :: List.map (fn p => prog_set constants p)
        (case prog of Named _ => [] | Any _ => [] | Both (a, b) => [a, b] | Seq (a, b) => [a, b] | If (a, b, c, d) => [a, b, c, d] | _ => []) @
        (case prog of Const _ => constants | _ => [])
      fun law () = by (law_for f (xt, y) :: fact state (gives (coded prog, xt, y)) :: fact state (Set y) :: sets) (meaning_formula (meaning_of (f, xt, y)))
      fun exists k use_values =
        let val names = List.tabulate (k, fn _ => new_name ())
            val p = case meaning_of (f, xt, y) of There_are (_, p) => p | _ => raise Fail "follow"
        in with_sets names p (law ()) [] (fn rs => fn known =>
             let
               fun parts h = case statement h of
                   Implies (Implies (p, Implies (q, False)), False) => parts (and_left h) @ parts (and_right h) | _ => [h]
             in use_values rs (List.concat (List.map parts known)) end) end
      (* y is a part of x *)
      fun part first =
        case x of
          Pair_of (a, b) =>
            exists 1 (fn [s] => (fn known =>
              let val e = by (pair_parts (term_of a, term_of b) (if first then (y, s) else (s, y)) :: set_known state a :: set_known state b :: fact state (Set y) :: known)
                            (Equal (if first then term_of a else term_of b, y))
              in proof (if first then a else b) (turn e) state end) | _ => raise Fail "follow")
        | One t =>
            (case List.find (fn (t', _, _) => t' = t) (#splits state) of
               SOME (_, (a, b), e) =>
                 let val fact = Q.replace [turn e] (fact state (gives (coded prog, t, y))) (gives (coded prog, term_of (Pair_of (a, b)), y))
                 in follow constants goal prog (Pair_of (a, b), y) (add [fact] state) proof end
             | NONE => exists 1 (fn [s] => (fn known =>
                 let val split = if first then (One y, One s) else (One s, One y)
                     val e = by known (Equal (t, term_of (Pair_of split)))
                 in proof (One y) (Q.reflexive y) {facts = known @ #facts state, splits = (t, split, e) :: #splits state} end) | _ => raise Fail "follow"))
    in case prog of
         Named _ => proof (One y) (Q.reflexive y) state
       | Any _ => proof (One y) (Q.reflexive y) state
       | Input => proof x (law ()) state
       | Const c => proof (One c) (law ()) state
       | Fst => part true
       | Snd => part false
       | Both (a, b) => exists 2 (fn [r, s] => (fn known =>
           follow constants goal a (x, r) (add known state) (fn t => fn e => fn state' =>
             let val state = after a t (add known state) state' in
             follow constants goal b (x, s) state (fn u => fn e' => fn state' =>
               let val state = after b u state state' val y_is = by known (Equal (y, Ordered (r, s)))
               in proof (Pair_of (t, u)) (Q.transitive y_is (Q.equal [e, e'] (Ordered (r, s), Ordered (term_of t, term_of u)))) state end) end)) | _ => raise Fail "follow")
       | Seq (a, b) => exists 1 (fn [r] => (fn known =>
           follow constants goal a (x, r) (add known state) (fn t => fn e => fn state' =>
             let val state = after a t (add known state) state'
                 val fact = Q.replace [turn e] (by known (gives (coded b, r, y))) (gives (coded b, term_of t, y))
             in follow constants goal b (t, y) (add [fact] state) proof end)) | _ => raise Fail "follow")
       | If (a, b, c, d) => exists 2 (fn [r, s] => (fn known =>
           let
             val either = List.last (List.filter (fn h => case statement h of Implies (Implies _, _) => true | _ => false) known)
             val simple = List.filter (fn h => case statement h of In _ => true | Implies (Forall _, _) => true | _ => false) known
           in
             follow constants goal a (x, r) (add simple state) (fn t => fn e => fn state' =>
               let val before_b = after a t (add simple state) state' in
               follow constants goal b (x, s) before_b (fn u => fn e' => fn state' =>
                 let
                   val state = after b u before_b state'
                   val same = Equal (term_of t, term_of u)
                   val back = discharge (Equal (r, s)) (Q.transitive (turn e) (Q.transitive (assume (Equal (r, s))) e'))
                   val there = discharge same (Q.transitive e (Q.transitive (assume same) (turn e')))
                   val (yes, no) = (And (same, gives (coded c, xt, y)), And (Not same, gives (coded d, xt, y)))
                   val cases = by [either, back, there] (Or (yes, no))
                   fun way h p = discharge h (follow constants goal p (x, y) (add [and_left (assume h), and_right (assume h)] state) proof)
                 in by [cases, way yes c, way no d] goal end) end) end) | _ => raise Fail "follow")
       | Go =>
           (case x of
              Pair_of (p, a) => exists 2 (fn [r, s] => (fn known =>
                let
                  val e = by (pair_parts (term_of p, term_of a) (r, s) :: set_known state p :: set_known state a :: known) (And (Equal (term_of p, r), Equal (term_of a, s)))
                  val equations = [and_left e, and_right e]
                  fun moved c = Q.replace equations (by known (In (Triple (r, s, y), c))) (In (Triple (term_of p, term_of a, y), c))
                in proof (One y) (Q.reflexive y) (add [moved gd, moved ev] state) end) | _ => raise Fail "follow")
            | One _ => raise Fail "follow: run needs a pair")
    end

  (* the value with all pairs that are known, and (its term = the term of the result) *)
  fun expand (splits : (term * (known_value * known_value) * theorem) list) value =
    let
      fun pair (a, b) =
        let val ((a', e), (b', e')) = (expand splits a, expand splits b)
        in (Pair_of (a', b'), Q.equal [e, e'] (Ordered (term_of a, term_of b), Ordered (term_of a', term_of b'))) end
    in case value of
         Pair_of (a, b) => pair (a, b)
       | One t => (case List.find (fn (t', _, _) => t' = t) splits of
            SOME (_, (a, b), e) => let val (value, e') = pair (a, b) in (value, Q.transitive e e') end
          | NONE => (value, Q.reflexive t))
    end

  (* ---- the program look: if its result is yes, then x occurs in l ---- *)
  val numbers = no_parts_set :: is (Set Nil) (code_set 5 []) :: List.map number_set [0, 1, 2, 3, 4, 5, 6, 7]
  val listed = Lists_.listed
  val Look = coded look
  val look_set = prog_set numbers look
  (* the result y for the input i, with other bound names than those in the proof, because i may have x and l *)
  fun says_of lookup (i, y) =
    let val (x, l) = (v "m.u", v "m.w")
    in every ["m.u", "m.w"] (chain [Set x, Set l, Equal (i, Ordered (lookup, Ordered (x, l))), Equal (y, yes)] (In (Ordered (x, l), oc))) end
  val look_says = says_of Look
  val look_law =
    let
      val (x, l) = (v "m.x", v "m.l")
    in
      by_recursion (Look, look_set) look_says (fn (i, y) => fn inner => fn known =>
        let
          val hyps = [Set x, Set l, Equal (i, Ordered (Look, Ordered (x, l))), Equal (y, yes)]
          val goal = In (Ordered (x, l), oc)
          val input = Pair_of (One Look, Pair_of (One x, One l))
          val given_here = List.map assume hyps
          val fact = Q.replace [turn (List.nth (given_here, 2))] (by known (gives (Look, i, y))) (gives (Look, term_of input, y))
          val state = {facts = fact :: List.take (given_here, 2) @ known, splits = []}
          val th = follow numbers goal look (input, y) state (fn t => fn e => fn (state as {facts, splits}) =>
            if term_of t = no then by [Q.transitive (turn e) (List.nth (given_here, 3)), less (0, 1)] goal
            else case expand splits (One l) of
              (Pair_of (One tag, Pair_of (One p, One m)), l_is) =>
                let
                  val sets = List.map (fn t => by facts (Set t)) [x, p, m] @ [List.nth (given_here, 3)]
                  val tag_is = by facts (Equal (tag, number 6))
                  val l_is = Q.transitive l_is (is (Equal (Ordered (tag, Ordered (p, m)), Cons (p, m))) (Q.equal [tag_is] (Ordered (tag, Ordered (p, m)), Ordered (number 6, Ordered (p, m)))))
                  val in_cons = if term_of t = yes then
                      let val e = by facts (Equal (p, x)) in Q.replace [turn e] (Lists_.first_in sets (p, m)) (In (Ordered (x, Cons (p, m)), oc)) end
                    else
                      let
                        val input = Ordered (Look, Ordered (x, m))
                        val all = pair_set (x, m) :: pair_set (Look, Ordered (x, m)) :: look_set :: sets @ facts
                        val here = by (values inner [input, y] :: all) (look_says (input, y))
                      in by (values here [x, m] :: Q.reflexive input :: Lists_.later_in sets (x, p, m) :: sets) (In (Ordered (x, Cons (p, m)), oc)) end
                in Q.replace [l_is] in_cons goal end
            | _ => raise Fail "look_law")
        in close ["m.x", "m.l"] (given hyps th) end)
    end

  (* ---- one step: if l is a proof list, then the result is one ---- *)
  val d = Lists_.d
  (* the law of look for a variable, since the program is large *)
  val lookup = v "m.k"
  val lookup_says = says_of lookup
  val lookup_law = every ["pr.x", "pr.y"] (chain [Set (v "pr.x"), Set (v "pr.y"), In (Triple (lookup, v "pr.x", v "pr.y"), Results)]
    (lookup_says (v "pr.x", v "pr.y")))
  val run_of_look = values (assume lookup_law)
  (* the constants in the programs for these rules are sets. Only those: a long list makes each step slow *)
  fun numbers_in rules =
    let
      fun collect (a, ns) = case a of
          D (a, b) => collect (a, collect (b, ns)) | C (n, a) => collect (a, if n < 8 orelse List.exists (fn m => m = n) ns then ns else n :: ns) | _ => ns
      val ns = List.foldl collect [] (List.concat (List.map (fn {result, premises, ...} : rule => result :: premises) rules))
    in look_set :: List.map number_set ns @ numbers end
  (* the programs for the rules in choices, with the theorems that they are sets. All with the variable lookup *)
  datatype programs = One_rule of {k : int, rule : rule, prog : term, is_set : theorem} | No_rule of {prog : term, is_set : theorem}
    | Two of {i : int, first : programs, second : programs, prog : term, is_set : theorem}
  fun program_of p = case p of One_rule {prog, is_set, ...} => (prog, is_set) | No_rule {prog, is_set} => (prog, is_set)
    | Two {prog, is_set, ...} => (prog, is_set)
  (* c, d: a law for choose i (c, d) *)
  fun chosen law (first, second) =
    let val ((c, c_set), (d, d_set)) = (program_of first, program_of second) in use d_set (use c_set (values law [c, d])) end
  fun rule_programs rules =
    let
      fun two_set i =
        let val hyps = [Set (v "m.c"), Set (v "m.d")]
        in close ["m.c", "m.d"] (given hyps (prog_set (List.map assume hyps @ numbers) (choose i (Any (v "m.c"), Any (v "m.d"))))) end
      val two_sets = List.tabulate (width rules, two_set)
      fun all None = No_rule {prog = coded (Const Nil), is_set = prog_set numbers (Const Nil)}
        | all (Rule (k, r)) =
            let val prog = rule_program_with lookup r
            in One_rule {k = k, rule = r, prog = coded prog, is_set = prog_set (assume (Set lookup) :: numbers_in [r]) prog} end
        | all (Choice (i, a, b)) =
            let
              val (first, second) = (all a, all b)
              val prog = coded (choose i (Any (#1 (program_of first)), Any (#1 (program_of second))))
            in Two {i = i, first = first, second = second, prog = prog, is_set = chosen (List.nth (two_sets, i)) (first, second)} end
    in all (choices rules) end
  (* from a theorem with the variable lookup: the same for the program look *)
  fun for_look th = use look_set (values (close ["m.k"] (discharge (Set lookup) th)) [Look])
  (* and th may use the law of look for the variable *)
  fun for_look_with_law th = use look_law (use look_set (values (close ["m.k"] (given [Set lookup, lookup_law] th)) [Look]))
  fun checker_law rules =
    let
      val clauses = List.map rule_clause rules
      val proof_clauses = proof_list_clauses oc clauses
      val lists = I.assumed d proof_clauses
      fun constants_of a = case a of X _ => [] | K t => [t] | D (a, b) => constants_of a @ constants_of b | C (_, a) => constants_of a
      val numbers = numbers_in rules
      val nil_in = by [closed_by lists 0 [], code_set 5 []] (In (Nil, d))
      val outside = Forall ("t", Implies (In (v "t", ev), In (v "t", Results)))
      val (i', l, y) = (v "m.i", v "m.l", v "m.y")
      val i = i'
      fun hyps_in c p = [Set i, Set l, Set y, In (Triple (p, Ordered (i, l), y), c), In (l, d)]
      val hyps_for = hyps_in ev
      val goal = In (y, d)
      (* p gives a proof list for each i and each proof list l *)
      fun works p = every ["m.i", "m.l", "m.y"] (chain (hyps_for p) goal)
      (* the same for Results, so without the variable ev *)
      fun works_always p = every ["m.i", "m.l", "m.y"] (chain (hyps_in Results p) goal)
      fun without_ev th =                                  (* ev is the class Results, and outside then holds *)
        let val th = values (for_results (discharge outside th)) [AllSets]
        in use (is (case statement th of Implies (h, _) => h | _ => raise Fail "checker") (values outer [AllSets])) th end
      fun by_follow rules p proof =
        let val (hyps, numbers) = (hyps_for (coded p), assume (Set lookup) :: numbers_in rules)
        in is (works (coded p)) (close ["m.i", "m.l", "m.y"] (given hyps
          (follow numbers goal p (Pair_of (One i, One l), y) {facts = List.map assume (hyps @ [outside]) @ numbers, splits = []} proof))) end
      (* the program for the rule k *)
      fun finish k t e ({facts, splits} : state) =
        if term_of t = Nil then Q.replace [e] nil_in goal
        else
          let
            fun find t = List.find (fn (t', _, _) => t' = t) splits
            fun first t = case find t of SOME (_, (a, _), _) => term_of a | NONE => raise Fail "checker: no pair"
            fun second t = case find t of SOME (_, (_, b), _) => term_of b | NONE => raise Fail "checker: no pair"
            fun has p = List.exists (fn h => statement h = p) facts
            val {variables, different, premises, result} = List.nth (rules, k)
            fun parts 1 t = [t] | parts m t = first t :: parts (m - 1) (second t)
            val xs = case variables of [] => [] | _ => parts (List.length variables) (second i)
            fun put a = List.foldl (fn ((x, t), a) => substitute_in_term (t, x, a)) (value a) (ListPair.zipEq (variables, xs))
            val sets = List.map (fn t => by facts (Set t)) (l :: xs)
            fun set a = case a of X _ => by sets (Set (put a)) | K t => by numbers (Set t)
              | D (a, b) => by [pair_set (put a, put b), set a, set b] (Set (Ordered (put a, put b)))
              | C (n, a) => by [pair_set (number n, put a), number_set n, set a] (Set (Ordered (number n, put a)))
            (* the premise was found in l *)
            fun premise a =
              let
                val t = put a
                val input = Ordered (lookup, Ordered (t, l))
                val r = case List.find (fn r => has (gives (lookup, input, r))) (yes_values ()) of
                    SOME r => r | NONE => raise Fail "checker: the premise was not looked up"
                val all = pair_set (t, l) :: pair_set (lookup, Ordered (t, l)) :: set a :: assume (Set lookup) :: sets @ facts
                val run = by (values (assume outside) [Triple (lookup, input, r)] :: facts) (In (Triple (lookup, input, r), Results))
                val here = by (run_of_look [input, r] :: run :: all) (lookup_says (input, r))
              in by (values here [t, l] :: Q.reflexive input :: all) (In (Ordered (t, l), oc)) end
            (* the terms r with (r = yes) *)
            and yes_values () = List.mapPartial (fn h => case statement h of
                Defined (_, [r, t]) => if t = yes andalso statement h = Equal (r, yes) then SOME r else NONE | _ => NONE) facts
            val found = List.map premise premises
            val sets = List.map set (result :: premises) @ sets
            val r = put result
            val longer = Cons (r, l)
            val th = by (closed_by lists (k + 1) (xs @ [l]) :: code_set 6 [r, l] :: found @ sets @ facts) (In (longer, d))
          in Q.replace [Q.transitive e (is (Equal (term_of t, longer)) (Q.reflexive longer))] th goal end
      (* c, d: the program that chooses between c and d by the digit i works *)
      fun two_works i =
        let
          val (c, d') = (v "m.c", v "m.d")
          val hyps = [Set c, Set d', works c, works d']
          val known = List.map assume hyps
          val prog = choose i (Any c, Any d')
          val sets = List.take (known, 2) @ numbers
          val hyps' = hyps_for (coded prog)
          val th = follow sets goal prog (Pair_of (One i', One l), y) {facts = List.map assume hyps' @ sets, splits = []} (fn _ => fn _ => fn {facts, ...} =>
            by (values (List.nth (known, 2)) [i', l, y] :: values (List.nth (known, 3)) [i', l, y] :: facts) goal)
        in close ["m.c", "m.d"] (given hyps (is (works (coded prog)) (close ["m.i", "m.l", "m.y"] (given hyps' th)))) end
      val all_two_works = List.tabulate (width rules, two_works)
      (* the program for all rules works. With the variable lookup *)
      val programs = rule_programs rules
      val all_set = #2 (program_of programs)
      fun all_work p =
        case p of
          No_rule _ => by_follow [] (Const Nil) (fn _ => fn e => fn _ => Q.replace [e] nil_in goal)
        | One_rule {k, rule, ...} => by_follow [rule] (rule_program_with lookup rule) (finish k)
        | Two {i, first, second, ...} => use (all_work second) (use (all_work first) (chosen (List.nth (all_two_works, i)) (first, second)))
      (* and now the program look for the variable *)
      val step = step_program rules
      val step_set = is (Set (coded step)) (for_look all_set)
      val step_law = is (works_always (coded step)) (for_look_with_law (without_ev (all_work programs)))
      (* ---- all steps: the result is a proof list. As look_says, for the input (loop, s) ---- *)
      (* for a variable Step in place of the program for one step, since that is large *)
      val Step = v "m.p"
      val given_step = [Set Step, works_always Step]
      val (program_set, step_set) = (step_set, assume (Set Step))
      val step_works = assume (works_always Step)
      val numbers = step_set :: numbers
      val loop = loop_with (Any Step)
      val Loop = coded loop
      val loop_set = prog_set numbers loop
      val numbers = loop_set :: numbers
      fun loop_says (i, y) = Forall ("m.v", chain [Set (v "m.v"), Equal (i, Ordered (Loop, v "m.v"))] (In (y, d)))
      val loop_law = by_recursion (Loop, loop_set) loop_says (fn (i, y) => fn inner => fn known =>
        let
          val s = v "m.s"
          val hyps = [Set s, Equal (i, Ordered (Loop, s))]
          val goal = In (y, d)
          val [s_set, i_is] = List.map assume hyps
          val run = Q.replace [turn i_is] (List.nth (known, 3)) (gives (Loop, Ordered (Loop, s), y))
          val th = follow numbers goal loop (Pair_of (One Loop, One s), y) {facts = run :: s_set :: known @ numbers, splits = []} (fn t => fn e => fn state =>
            if term_of t = Nil then Q.replace [e] nil_in goal
            else
              let
                fun parts t = case List.find (fn (t', _, _) => t' = t) (#splits state) of
                    SOME (_, (a, b), _) => (term_of a, term_of b) | NONE => raise Fail "checker: no pair"
                val (one, rest) = parts (#2 (parts s))
                (* the inner run gave r for the other steps *)
                val inner_input = Ordered (Loop, rest)
                val r = valOf (List.find (fn r => List.exists (fn h => statement h = gives (Loop, inner_input, r)) (#facts state))
                  (List.mapPartial (fn h => case statement h of Implies (Forall (_, Implies (In (r, _), _)), _) => SOME r | _ => NONE) (#facts state)))
                val sets = List.map (fn t => fact state (Set t)) [one, rest, r, y] @ [pair_set (Loop, rest), loop_set]
                val here = by (values inner [inner_input, r] :: fact state (In (Triple (Loop, inner_input, r), gd)) :: sets) (loop_says (inner_input, r))
                val r_in = by (values here [rest] :: Q.reflexive inner_input :: sets) (In (r, d))
                val run = by [values (assume outside) [Triple (Step, Ordered (one, r), y)], fact state (gives (Step, Ordered (one, r), y))]
                  (In (Triple (Step, Ordered (one, r), y), Results))
              in by (values step_works [one, r, y] :: run :: r_in :: sets) goal end)
        in is (loop_says (i, y)) (close ["m.s"] (given hyps th)) end)
      (* ---- the checker ---- *)
      val check = checker_with (Any Step)
      val Check = coded check
      val check_set = prog_set numbers check
      val check_law =
        let
          val s = v "m.s"
          val hyps = [Set s, Set y, gives (Check, s, y)]
          val th = follow numbers (In (y, d)) check (One s, y) {facts = List.map assume (hyps @ [outside]) @ numbers, splits = []} (fn t => fn e => fn state =>
            let
              val input = Ordered (Loop, s)
              val run = by (values (assume outside) [Triple (Loop, input, y)] :: #facts state) (In (Triple (Loop, input, y), Results))
              val here = by [values loop_law [input, y], run, pair_set (Loop, s), loop_set, assume (Set s), assume (Set y)] (loop_says (input, y))
            in by [values here [s], Q.reflexive input, assume (Set s)] (In (y, d)) end)
        in close ["m.p"] (given given_step (close ["m.s", "m.y"] (given hyps th))) end
      val check_law = use step_law (use program_set (values check_law [coded step]))
      val Check = coded (checker rules)
      (* what occurs in the result follows from the rules *)
      val x = v "m.x"
      val s = v "m.s"
      val final =
        let
          val hyps = [Set s, Set y, Set x, gives (Check, s, y), In (Ordered (x, y), oc)]
          val {sound, ...} = Lists_.laws clauses
          val known = List.map assume hyps
          val y_in = by (values check_law [s, y] :: known) (In (y, d))
        in close ["m.s", "m.y", "m.x"] (given hyps (by (values (values sound [y]) [x] :: y_in :: known) (In (x, Lists_.here)))) end
      val th = without_ev final
      val th = List.foldl (fn (m, th) => with_class m th) th (List.map M.meaning
        [("pf.c", Clauses.Least clauses, clauses), ("pf.d", Clauses.Least proof_clauses, proof_clauses), ("pf.oc", Listed, listed_clauses)])
    in is (checked_is_proved rules) th end
  (* for sets s, y, x: if y is the result of the checker for the steps s, and x occurs in y, then x follows from the rules *)
  and checked_is_proved rules =
    let val (s, y, x) = (v "m.s", v "m.y", v "m.x")
    in every ["m.s", "m.y", "m.x"] (chain [Set s, Set y, Set x, In (Triple (coded (checker rules), s, y), Results), In (Ordered (x, y), Listed)]
         (In (x, Clauses.Least (List.map rule_clause rules)))) end

  (* ---- to run a program: a proof of its result, for an input that is written out. The steps are clauses, so no search is needed.
     The proof assumes the clauses for ev, and that gd has all sets. programs: the programs that may be constants.
     known: theorems about variables, that they are sets or different. unfold t x: the result of the program (Any t) for x ---- *)
  val all_in_gd = Forall ("t", Implies (Set (v "t"), In (v "t", gd)))
  fun run_program {known, unfold} programs prog input =
    let
      val constant_sets = known @ List.map (fn p => prog_set (known @ numbers) p) programs
      (* a part of the input is used in many steps, so what was made for a tree is kept *)
      fun kept find make (t : tree) =
        case List.find (fn (t', _) => t' = t) (!find) of
          SOME (_, a) => a | NONE => let val a = make t in find := (t, a) :: !find; a end
      val (terms, sets_kept) = (ref [] : (tree * term) list ref, ref [] : (tree * theorem) list ref)
      fun tree_term t = kept terms (fn Pair_tree (a, b) => Ordered (tree_term a, tree_term b) | t => CheckerNames.tree_term t) t
      fun tree_set t = kept sets_kept tree_set' t
      and tree_set' t = case t of
          Number n => number_set n | Nothing => no_parts_set | Program p => prog_set (constant_sets @ numbers) p
        | Set_tree t => by known (Set t)
        | Pair_tree (a, b) => by [pair_set (tree_term a, tree_term b), tree_set a, tree_set b] (Set (tree_term t))
      (* a constant of a program *)
      fun constant c =
        if c = Nil then nil_tree
        else case List.find (fn p => coded p = c) programs of
            SOME p => Program p
          | NONE => if c = No_parts then Nothing else
              case c of
                  Variable _ => Set_tree c
                | _ => let fun find n = if n > 100 then (if List.exists (fn h => statement h = Set c) known then Set_tree c
                                      else raise Fail "run_program: a constant that is not known") else if c = number n then Number n else find (n + 1) in find 0 end
      (* two trees are different *)
      fun differ (s, t) =
        let val (e, e') = (Equal (tree_term s, tree_term t), Equal (tree_term t, tree_term s))
            fun find p = List.find (fn h => statement h = Not p) known
        in case (find e, find e') of
             (SOME h, _) => h | (_, SOME h) => discharge e (by [h, turn (assume e)] False) | _ => differ' (s, t) end
      and differ' (Number i, Number j) =
            if i < j then less (i, j) else let val e = Equal (number i, number j) in discharge e (by [less (j, i), turn (assume e)] False) end
        | differ' (s as Pair_tree (a, b), t as Pair_tree (a', b')) =
            let val e = Equal (tree_term s, tree_term t)
                val one = if a <> a' then differ (a, a') else differ (b, b')
            in by (pair_parts (tree_term a, tree_term b) (tree_term a', tree_term b') :: one :: List.map tree_set [a, b, a', b']) (Not e) end
        | differ' _ = raise Fail "run_program: can not see that these are different"
      fun same (a, b) = tree_term a = tree_term b
      fun run prog x =
        let
          val f = coded prog
          val xt = tree_term x
          fun done i ts y more =
            let val yt = tree_term y
            in (y, by (closed_by results i ts :: pair_set (xt, yt) :: pair_set (f, Ordered (xt, yt)) :: prog_set (constant_sets @ numbers) prog ::
                       tree_set x :: tree_set y :: more) (gives (f, xt, yt))) end
          fun sets ps = List.map (prog_set (constant_sets @ numbers)) ps
        in case prog of
             Named p => run p x
           | Any t => unfold run t x
           | Input => done 0 [xt] x []
           | Const c =>
               let val y = constant c
                   val th = by (closed_by results 1 [c, xt] :: pair_set (xt, c) :: pair_set (f, Ordered (xt, c)) :: prog_set (constant_sets @ numbers) prog ::
                                [tree_set x, is (Set c) (tree_set y)]) (gives (f, xt, c))
               in (y, is (gives (f, xt, tree_term y)) th) end
           | Fst => (case x of Pair_tree (a, b) => done 3 [tree_term a, tree_term b] a [tree_set b] | _ => raise Fail "run_program: no pair")
           | Snd => (case x of Pair_tree (a, b) => done 4 [tree_term a, tree_term b] b [tree_set a] | _ => raise Fail "run_program: no pair")
           | Both (a, b) =>
               let val ((r, one), (s, two)) = (run a x, run b x)
               in done 2 [coded a, coded b, xt, tree_term r, tree_term s] (Pair_tree (r, s)) (one :: two :: tree_set r :: tree_set s :: sets [a, b]) end
           | Seq (a, b) =>
               let val (r, one) = run a x val (y, two) = run b r
               in done 5 [coded a, coded b, xt, tree_term r, tree_term y] y (one :: two :: tree_set r :: sets [a, b]) end
           | If (a, b, c, d) =>
               let val ((r, one), (s, two)) = (run a x, run b x)
                   val (rt, st) = (tree_term r, tree_term s)
               in if same (r, s) then
                    let val (y, three) = run c x
                    in done 6 [coded a, coded b, coded c, coded d, xt, rt, tree_term y] y (one :: two :: three :: tree_set r :: sets [a, b, c, d]) end
                  else
                    let val (y, three) = run d x
                    in done 7 [coded a, coded b, coded c, coded d, xt, rt, st, tree_term y] y
                         (one :: two :: three :: differ (r, s) :: tree_set r :: tree_set s :: sets [a, b, c, d]) end end
           | Go =>
               (case x of
                  Pair_tree (Program p, a) =>
                    let val (y, one) = run p a
                        val (pt, at, yt) = (coded p, tree_term a, tree_term y)
                    in done 8 [pt, at, yt] y [one, tree_set a, prog_set (constant_sets @ numbers) p, pair_set (at, yt), pair_set (pt, Ordered (at, yt)),
                         values (assume all_in_gd) [Triple (pt, at, yt)]] end
                | _ => raise Fail "run_program: no program to run")
        end
    in run prog input end
  (* the same as a theorem about Results, from a proof with all_in_gd *)
  fun about_results th =
    let
      val th = values (for_results (discharge all_in_gd th)) [AllSets]
      val all = generalisation "t" (discharge (Set (v "t")) (by [N.member (v "t", AllSets), assume (Set (v "t"))] (In (v "t", AllSets))))
    in use (is (case statement th of Implies (h, _) => h | _ => raise Fail "about_results") all) th end

  (* ---- the result of the checker for the steps input. The program is a large term. So this is first proved for variables in
     place of the programs look, step and loop, where it is assumed that what they do is what their parts do ---- *)
  val (step_var, loop_var) = (v "m.p", v "m.lp")
  fun does (p, t) = every ["m.x", "m.y"] (Implies (gives (p, v "m.x", v "m.y"), gives (t, v "m.x", v "m.y")))
  (* for the input ((k, a), l), what p does is what t does *)
  fun input_of (k, a, l) = Pair_tree (Pair_tree (k, a), l)
  fun does_for ds (p, t) =
    let val x = tree_term (input_of (ds, Set_tree (v "m.a"), Set_tree (v "m.l")))
    in every ["m.a", "m.l", "m.y"] (chain (List.map Set [v "m.a", v "m.l", v "m.y"] @ [gives (p, x, v "m.y")]) (gives (t, x, v "m.y"))) end
  fun checker_result rules input =
    let
      val used = ref [] : (int * formula) list ref         (* the rules in the steps, and what is assumed for each *)
      fun rule_of k = rule_program_with lookup (List.nth (rules, k))
      val numbers = numbers_in rules
      val variables = List.map (assume o Set) [lookup, step_var, loop_var]
      val known = variables @ numbers
      fun apply h (y, one) ts th = (y, List.foldl (fn (h, th) => use h th) (values th (ts @ [tree_term y])) (h y @ [one]))
      (* the number with these digits *)
      fun number_of ds =
        let fun all n (Pair_tree (Number d, ds)) = all (2 * n + d) ds | all n Nothing = n | all _ _ = raise Fail "checker_result: a step without a number"
        in all 0 ds end
      fun unfold run t x =
        if t = lookup then apply (fn _ => []) (run look x) [tree_term x] (assume (does (coded look, lookup)))
        else if t = loop_var then apply (fn _ => []) (run (loop_with (Any step_var)) x) [tree_term x] (assume (does (coded (loop_with (Any step_var)), loop_var)))
        else case x of
            Pair_tree (Pair_tree (ds, a), l) =>
              let
                val k = number_of ds
                val h = does_for ds (coded (rule_of k), step_var)
                val () = if List.exists (fn (j, _) => j = k) (!used) then () else used := (k, h) :: !used
              in apply (fn y => List.map tree_is_set [a, l, y]) (run (rule_of k) x) [tree_term a, tree_term l] (assume h) end
          | _ => raise Fail "checker_result: a step without a number"
      and tree_is_set t =
        case t of
          Number n => number_set n | Nothing => no_parts_set | Pair_tree (a, b) => by [pair_set (tree_term a, tree_term b), tree_is_set a, tree_is_set b] (Set (tree_term t))
        | Program p => prog_set (known @ numbers) p | Set_tree t => by known (Set t)
      val (answer, th) = run_program {known = known, unfold = unfold} [Any lookup, Any loop_var] (again (Const loop_var, Input)) input
      (* the programs for the variables *)
      val hyps = List.map Set [lookup, step_var, loop_var] @ [does (coded look, lookup), does (coded (loop_with (Any step_var)), loop_var)] @ List.map #2 (!used)
      val names = ["m.k", "m.p", "m.lp"]
      val (step, loop) = (step_program rules, loop_program rules)
      val th = values (close names (given hyps th)) [Look, coded step, coded loop]
      fun trivial p = let val h = gives (p, v "m.x", v "m.y") in close ["m.x", "m.y"] (discharge h (assume h)) end
      val programs = rule_programs rules
      val all_set = #2 (program_of programs)
      val names = ["m.a", "m.l", "m.y"]
      val [a, l, y] = List.map v names
      val sets_here = List.map (assume o Set) [a, l, y]
      (* what the program for the rule k does is what the whole program does *)
      fun step_does k =
        let
          val ds = digits (width rules) k
          val input = input_of (digits_tree ds, Set_tree a, Set_tree l)
          fun does_here p = gives (p, tree_term input, y)
          (* c, d: what one of them does is what choose i (c, d) does *)
          fun choice i =
            let
              val (c, d) = (v "m.c", v "m.d")
              val h = does_here (if List.nth (ds, i) = 0 then c else d)
              val hyps = [Set c, Set d]
              val (_, th) = run_program {known = List.map assume (h :: hyps) @ sets_here, unfold = fn _ => fn _ => fn _ => (Set_tree y, assume h)} []
                (choose i (Any c, Any d)) input
            in close ["m.c", "m.d"] (given (hyps @ [h]) th) end
          fun up p =
            case p of
              Two {i, first, second, ...} => use (up (if List.nth (ds, i) = 0 then first else second)) (chosen (choice i) (first, second))
            | _ => assume (does_here (#1 (program_of p)))
          fun leaf p = case p of Two {i, first, second, ...} => leaf (if List.nth (ds, i) = 0 then first else second) | _ => #1 (program_of p)
        in for_look (close names (given (List.map Set [a, l, y] @ [does_here (leaf programs)]) (up programs))) end
      val step_set = is (Set (coded step)) (for_look all_set)
      val loop_set =
        let val th = prog_set (assume (Set step_var) :: numbers) (loop_with (Any step_var))
        in is (Set (coded loop)) (use step_set (values (close ["m.p"] (discharge (Set step_var) th)) [coded step])) end
      val proofs = [look_set, step_set, loop_set, trivial Look, trivial (coded loop)] @ List.map (step_does o #1) (!used)
      val th = List.foldl (fn (h, th) => use (case statement th of Implies (p, _) => is p h | _ => raise Fail "checker_result") th) th proofs
    in (answer, is (In (Triple (coded (checker rules), tree_term input, tree_term answer), Results)) (about_results th)) end
end;
