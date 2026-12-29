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

    (* programs, before they are coded *)
    datatype prog = Input | Const of term | Both of prog * prog | Fst | Snd | Seq of prog * prog | If of prog * prog * prog * prog | Go
    fun coded prog =
      case prog of
        Input => Same_input | Const c => Constant c | Both (a, b) => Two (coded a, coded b) | Fst => First | Snd => Second
      | Seq (a, b) => Then (coded a, coded b) | If (a, b, c, d) => Test (coded a, coded b, coded c, coded d) | Go => Run
    fun form prog =
      case prog of
        Input => (0, []) | Const c => (1, [c]) | Both (a, b) => (2, [coded a, coded b]) | Fst => (3, []) | Snd => (4, [])
      | Seq (a, b) => (5, [coded a, coded b]) | If (a, b, c, d) => (6, [coded a, coded b, coded c, coded d]) | Go => (7, [])
    (* the result of the program p for the pair of p and the result of a *)
    fun again (self, a) = Seq (Both (self, Both (self, a)), Go)
    val (yes, no) = (number 1, number 0)
    (* input (self, (x, l)): yes, if x occurs in the list l *)
    val look =
      let
        val (self, x, l) = (Fst, Seq (Snd, Fst), Seq (Snd, Snd))
        val (tag, first, rest) = (Seq (l, Fst), Seq (l, Seq (Snd, Fst)), Seq (l, Seq (Snd, Snd)))
      in If (l, Const Nil, Const no, If (tag, Const (number 6), If (first, x, Const yes, again (self, Both (x, rest))), Const no)) end
  end
end;

functor Checker (structure Before : STAGE03 structure S : STAGE04 where type stage03 = Before.theorem
                 val definitions : Kernel.theorem list) =
struct
  structure P = Programs (structure Before = Before structure S = S val definitions = definitions)
  structure L = ProofLists (structure Before = Before structure S = S val definitions = definitions)
  open Terms S P.M.H.Tools.Rules P.M Names P.M.H CodeNames QuantifierNames ProgramNames ProofNames CheckerNames P
  val oc = L.oc
  (* ---- to follow a program step by step ---- *)
  (* what is known about a set: only a term, or that it is a pair *)
  datatype known_value = One of term | Pair_of of known_value * known_value
  fun term_of (One t) = t | term_of (Pair_of (a, b)) = Ordered (term_of a, term_of b)
  (* facts: theorems. splits: (t, (a, b), (t = (a, b))) for the terms t that are pairs *)
  type state = {facts : theorem list, splits : (term * (known_value * known_value) * theorem) list}
  fun add ths ({facts, splits} : state) : state = {facts = ths @ facts, splits = splits}
  val count = ref 0
  fun new_name () = (count := !count + 1; "q.v" ^ Int.toString (!count))
  fun set_known (state : state) value =
    case value of
      One t => by (#facts state) (Set t)
    | Pair_of (a, b) => by [pair_set (term_of a, term_of b), set_known state a, set_known state b] (Set (term_of value))
  (* the program is a set. constants: their theorems *)
  fun prog_set constants prog =
    let
      val inner = case prog of
          Both (a, b) => [a, b] | Seq (a, b) => [a, b] | If (a, b, c, d) => [a, b, c, d] | _ => []
      val known = case prog of Const c => constants | _ => List.map (prog_set constants) inner
    in program_set known (form prog) end
  (* goal, from the fact that y is the result of prog for the value x. proof t (y = t) state: a proof of goal, for each way through
     the program *)
  fun follow constants goal prog (x, y) (state : state) (proof : known_value -> theorem -> state -> theorem) =
    let
      val xt = term_of x
      val f = form prog
      val sets = set_known state x :: List.map (fn p => prog_set constants p)
        (case prog of Both (a, b) => [a, b] | Seq (a, b) => [a, b] | If (a, b, c, d) => [a, b, c, d] | _ => []) @
        (case prog of Const _ => constants | _ => [])
      val law = by (law_for f (xt, y) :: sets @ #facts state) (meaning_formula (meaning_of (f, xt, y)))
      fun exists k use_values =
        let val names = List.tabulate (k, fn _ => new_name ())
            val p = case meaning_of (f, xt, y) of There_are (_, p) => p | _ => raise Fail "follow"
        in with_sets names p law [] (fn rs => fn known =>
             let
               fun parts h = case statement h of
                   Implies (Implies (p, Implies (q, False)), False) => parts (and_left h) @ parts (and_right h) | _ => [h]
             in use_values rs (List.concat (List.map parts known)) end) end
      (* y is a part of x *)
      fun part first =
        case x of
          Pair_of (a, b) =>
            exists 1 (fn [s] => (fn known =>
              let val e = by (pair_parts (term_of a, term_of b) (if first then (y, s) else (s, y)) :: set_known state a :: set_known state b :: known @ #facts state)
                            (Equal (if first then term_of a else term_of b, y))
              in proof (if first then a else b) (turn e) state end) | _ => raise Fail "follow")
        | One t =>
            (case List.find (fn (t', _, _) => t' = t) (#splits state) of
               SOME (_, (a, b), e) =>
                 let val fact = Q.replace [turn e] (by (#facts state) (gives (coded prog, t, y))) (gives (coded prog, term_of (Pair_of (a, b)), y))
                 in follow constants goal prog (Pair_of (a, b), y) (add [fact] state) proof end
             | NONE => exists 1 (fn [s] => (fn known =>
                 let val split = if first then (One y, One s) else (One s, One y)
                     val e = by known (Equal (t, term_of (Pair_of split)))
                 in proof (One y) (Q.reflexive y) {facts = known @ #facts state, splits = (t, split, e) :: #splits state} end) | _ => raise Fail "follow"))
    in case prog of
         Input => proof x law state
       | Const c => proof (One c) law state
       | Fst => part true
       | Snd => part false
       | Both (a, b) => exists 2 (fn [r, s] => (fn known =>
           follow constants goal a (x, r) (add known state) (fn t => fn e => fn state =>
             follow constants goal b (x, s) state (fn u => fn e' => fn state =>
               let val y_is = by known (Equal (y, Ordered (r, s)))
               in proof (Pair_of (t, u)) (Q.transitive y_is (Q.equal [e, e'] (Ordered (r, s), Ordered (term_of t, term_of u)))) state end))) | _ => raise Fail "follow")
       | Seq (a, b) => exists 1 (fn [r] => (fn known =>
           follow constants goal a (x, r) (add known state) (fn t => fn e => fn state =>
             let val fact = Q.replace [turn e] (by known (gives (coded b, r, y))) (gives (coded b, term_of t, y))
             in follow constants goal b (t, y) (add [fact] state) proof end)) | _ => raise Fail "follow")
       | If (a, b, c, d) => exists 2 (fn [r, s] => (fn known =>
           let
             val either = List.last (List.filter (fn h => case statement h of Implies (Implies _, _) => true | _ => false) known)
             val simple = List.filter (fn h => case statement h of In _ => true | Implies (Forall _, _) => true | _ => false) known
           in
             follow constants goal a (x, r) (add simple state) (fn t => fn e => fn state =>
               follow constants goal b (x, s) state (fn u => fn e' => fn state =>
                 let
                   val same = Equal (term_of t, term_of u)
                   val back = discharge (Equal (r, s)) (Q.transitive (turn e) (Q.transitive (assume (Equal (r, s))) e'))
                   val there = discharge same (Q.transitive e (Q.transitive (assume same) (turn e')))
                   val (yes, no) = (And (same, gives (coded c, xt, y)), And (Not same, gives (coded d, xt, y)))
                   val cases = by [either, back, there] (Or (yes, no))
                   fun way h p = discharge h (follow constants goal p (x, y) (add [and_left (assume h), and_right (assume h)] state) proof)
                 in by [cases, way yes c, way no d] goal end)) end) | _ => raise Fail "follow")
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

  (* ---- the program look: if its result is yes, then x occurs in l ---- *)
  val numbers = Q.reflexive No_parts :: is (Set Nil) (code_set 5 []) :: List.map number_set [0, 1, 2, 3, 4, 5, 6, 7]
  val listed = L.listed
  val Look = coded look
  val look_set = prog_set numbers look
  val look_law =
    let
      val (x, l) = (v "m.x", v "m.l")
      fun says (i, y) = every ["m.x", "m.l"] (chain [Set x, Set l, Equal (i, Ordered (Look, Ordered (x, l))), Equal (y, yes)] (In (Ordered (x, l), oc)))
    in
      by_recursion (Look, look_set) says (fn (i, y) => fn inner => fn known =>
        let
          val hyps = [Set x, Set l, Equal (i, Ordered (Look, Ordered (x, l))), Equal (y, yes)]
          val goal = In (Ordered (x, l), oc)
          val input = Pair_of (One Look, Pair_of (One x, One l))
          val given_here = List.map assume hyps
          val fact = Q.replace [turn (List.nth (given_here, 2))] (by known (gives (Look, i, y))) (gives (Look, term_of input, y))
          val state = {facts = fact :: List.take (given_here, 2) @ known, splits = []}
          val th = follow numbers goal look (input, y) state (fn t => fn e => fn (state as {facts, splits}) =>
            let val y_is = Q.transitive (turn e) (List.nth (given_here, 3))     (* the result is yes *)
            in print "PATH\n"; List.app (fn h => print ("  F " ^ Dbg.f (statement h) ^ "\n")) (y_is :: facts); assume goal end)
        in close ["m.x", "m.l"] (given hyps th) end)
    end
end;
