(* theory_chain/SetTheory/programs.ML: programs as sets, proved in Stage04. Load after natural.ML. Untrusted: each step is made
   by S.

   A program gets one set and has at most one result. The language is small, so that proofs about it are short: there are no
   variables, only programs that are put together. A program can run another program that it finds in its input (Run). So it can
   get itself as a part of its input and run itself again: this gives loops and recursion. Some programs have no result, because
   they never end or because their input has the wrong shape. This is the second part of 4.2 in ../STEPS.txt. *)
structure ProgramNames =
struct
  local
    open Terms Names Symbols CodeNames QuantifierNames
    val v = Variable
    val [c, f, g, h, k, p, a, r, s, x, y, z] = List.map v ["c", "f", "g", "h", "k", "p", "a", "r", "s", "x", "y", "z"]
    fun all_of ps = case List.rev ps of last :: rest => List.foldl And last rest | [] => Not False
  in
    (* the code of a program: its number and its parts *)
    fun new_number n = symbol "number" [] (kind_number n) []
    (* [WHY] The codes are large terms and are needed all the time, so those of the small numbers are made only once *)
    val small_numbers = Vector.tabulate (128, new_number)
    fun number n = if 0 <= n andalso n < 128 then Vector.sub (small_numbers, n) else new_number n
    val No_parts = symbol "none" [] EmptyClass []
    fun program n ts = Ordered (number n, case ts of [] => No_parts | _ =>
      let fun all [t] = t | all (t :: ts) = Ordered (t, all ts) | all [] = raise Fail "program" in all ts end)
    val Same_input = program 0 []                            (* x: x *)
    fun Constant c = program 1 [c]                           (* x: c *)
    fun Two (f, g) = program 2 [f, g]                        (* x: the pair of the results of f and g for x *)
    val First = program 3 []                                 (* (r, s): r *)
    val Second = program 4 []                                (* (r, s): s *)
    fun Then (f, g) = program 5 [f, g]                       (* x: the result of g for the result of f for x *)
    fun Test (f, g, h, k) = program 6 [f, g, h, k]           (* x: if f and g have the same result for x, that of h, if not, that of k *)
    val Run = program 7 []                                   (* (p, a): the result of the program p for a *)
    fun result_clauses gd : Clauses.clause list =
      let
        fun clause ts side premises (f, x, y) : Clauses.clause =
          {variables = List.map (fn Variable z => z | _ => raise Fail "clause") ts, side = all_of (List.map Set ts @ side),
           premises = List.map Triple premises, result = Triple (f, x, y)}
      in [clause [x] [] [] (Same_input, x, x),
          clause [c, x] [] [] (Constant c, x, c),
          clause [f, g, x, r, s] [] [(f, x, r), (g, x, s)] (Two (f, g), x, Ordered (r, s)),
          clause [r, s] [] [] (First, Ordered (r, s), r),
          clause [r, s] [] [] (Second, Ordered (r, s), s),
          clause [f, g, x, r, y] [] [(f, x, r), (g, r, y)] (Then (f, g), x, y),
          clause [f, g, h, k, x, r, y] [] [(f, x, r), (g, x, r), (h, x, y)] (Test (f, g, h, k), x, y),
          clause [f, g, h, k, x, r, s, y] [Not (Equal (r, s))] [(f, x, r), (g, x, s), (k, x, y)] (Test (f, g, h, k), x, y),
          clause [p, a, y] [In (Triple (p, a, y), gd)] [(p, a, y)] (Run, Ordered (p, a), y)] end
    (* (f, (x, y)): y is the result of the program f for x, if each run of a program inside is in the class gd. gd is only for
       proofs: with all sets for gd this is the meaning of programs *)
    local val results = symbol "results" ["gd"] (Clauses.Least (result_clauses (v "gd"))) in fun ResultsIn gd = results [gd] end
    val Results = ResultsIn AllSets
  end
end;

functor Programs (structure Before : STAGE03 structure S : STAGE04 where type stage03 = Before.theorem
                  val definitions : Kernel.theorem list) =
struct
  structure M = Natural (structure Before = Before structure S = S val definitions = definitions)
  open Terms S M.H.Tools.Rules M Names M.H CodeNames QuantifierNames ProgramNames
  val (gd, ev) = (v "gd", v "ev")
  val clauses = result_clauses gd
  val results = I.assumed ev clauses
  val [c, f, g, h, k, p, a, r, s, x, y, z] = List.map v ["c", "f", "g", "h", "k", "p", "a", "r", "s", "x", "y", "z"]
  fun gives (f, x, y) = In (Triple (f, x, y), ev)
  fun primed t = List.foldl (fn (n, t) => substitute_in_term (v (n ^ "'"), n, t)) t ["c", "f", "g", "h", "k", "p", "a", "r", "s", "x", "y", "z"]
  val turn = Q.symmetric
  val [r', s', p', a'] = List.map v ["r'", "s'", "p'", "a'"]

  (* ---- codes of programs. A form: the number and the parts ---- *)
  (* the theorems found so far. [WHY] Almost every step of a proof about programs needs some of them *)
  fun kept make =
    let val found = ref []
    in fn a => case List.find (fn (b, _) => a = b) (!found) of SOME (_, th) => th | NONE => let val th = make a in found := (a, th) :: !found; th end end
  val number_set = kept (fn n => is (Set (number n)) (C.number_set n))
  val less : int * int -> theorem = kept (fn (m, n) => is (Not (Equal (number m, number n))) (C.less (m, n)))
  val no_parts_set = is (Set No_parts) N.empty_is_set
  fun parts_term [] = No_parts | parts_term ts = tuple ts
  (* known: the parts are sets *)
  fun parts_known known ts = case ts of [] => no_parts_set | [t] => by known (Set t) | _ => by (tuple_sets ts @ known) (Set (tuple ts))
  fun program_set known (n, ts) = by [pair_set (number n, parts_term ts), number_set n, parts_known known ts] (Set (program n ts))
  (* from equal programs of the same form: the equations of their parts. Else a contradiction *)
  datatype compared = Clash of theorem | Equations of theorem list
  fun compare known e (n, ts) (n', ts') =
    let val both = by [pair_parts (number n, parts_term ts) (number n', parts_term ts'), number_set n, number_set n',
                       parts_known known ts, parts_known known ts', e] (And (Equal (number n, number n'), Equal (parts_term ts, parts_term ts')))
    in if n < n' then Clash (by [less (n, n'), both] False)
       else if n' < n then Clash (by [less (n', n), turn (and_left both)] False)
       else Equations (case ts of [] => [] | [_] => [and_right both]
         | _ => let val all = and_right both :: tuple_parts ts ts' @ tuple_sets ts @ tuple_sets ts' @ known
                in ListPair.mapEq (fn (t, t') => by all (Equal (t, t'))) (ts, ts') end) end

  (* ---- what the result of a program of each form is ---- *)
  (* the form, and the input and the result, of the n-th clause *)
  val forms = [((0, []), x, x), ((1, [c]), x, c), ((2, [f, g]), x, Ordered (r, s)), ((3, []), Ordered (r, s), r), ((4, []), Ordered (r, s), s),
    ((5, [f, g]), x, y), ((6, [f, g, h, k]), x, y), ((6, [f, g, h, k]), x, y), ((7, []), Ordered (p, a), y)]
  (* goal, from (form, x, y) in ev: proof n h equations: the n-th clause, with equations for the parts, the input and the result *)
  fun invert known ((form as (n, ts)), x, y) goal proof =
    I.by_cases results clauses (Triple (program n ts, x, y)) goal (fn i => fn h =>
      let
        val ((n', ts'), x', y') = List.nth (forms, i)
        val (ts', x', y') = (List.map primed ts', primed x', primed y')
        val known = h :: known
        val sets = pair_set (r', s') :: pair_set (p', a') :: known
        val mine = program_set known form
        val other = program_set known (n', ts')
        val whole = by (triple_parts (program n ts, x, y) (program n' ts', x', y') @ mine :: other :: sets)
          (And (Equal (program n ts, program n' ts'), And (Equal (x, x'), Equal (y, y'))))
      in case compare known (and_left whole) form (n', ts') of
           Clash th => by [th] goal
         | Equations es => proof i known (es @ [and_left (and_right whole), and_right (and_right whole)]) end)

  (* (exists r (exists s (they are sets and p (r, s)))), with one variable or two. some_values: from p for the terms ts *)
  val bound = ["k.r", "k.s"]
  fun some_sets n p =
    let val xs = List.take (bound, n) in some xs (List.foldr And (p (List.map v xs)) (List.map (Set o v) xs)) end
  fun some_values known ts p =
    let
      val xs = List.take (bound, List.length ts)
      val body = List.foldr And (p (List.map v xs)) (List.map (Set o v) xs)
      fun up (x :: xs) (t :: ts) body =
            witness (t, x, some xs body) (up xs ts (substitute (t, x, body)))
        | up _ _ body = by known body
    in up xs ts body end
  (* a proof of goal from the sets that exist: proof rs known, for new variables rs *)
  fun with_sets names p th known proof =
    let
      fun open_all (z :: zs) th rs = take z th (fn h => open_all zs h (rs @ [v z]))
        | open_all [] h rs = proof rs (h :: known)
    in open_all names th [] end

  (* what (f, x, y) in ev says for each form: the variables, the form, and p (r, s), for sets r and s that exist *)
  datatype meaning_of_form = Is of formula | There_are of int * (term list -> formula)
  fun two p = There_are (2, fn [r, s] => p (r, s) | _ => raise Fail "two")
  fun one p = There_are (1, fn [r] => p r | _ => raise Fail "one")
  fun meaning_of ((n, ts), x, y) =
    case (n, ts) of
      (0, []) => Is (Equal (y, x))
    | (1, [c]) => Is (Equal (y, c))
    | (2, [f, g]) => two (fn (r, s) => And (Equal (y, Ordered (r, s)), And (gives (f, x, r), gives (g, x, s))))
    | (3, []) => one (fn s => Equal (x, Ordered (y, s)))
    | (4, []) => one (fn r => Equal (x, Ordered (r, y)))
    | (5, [f, g]) => one (fn r => And (gives (f, x, r), gives (g, r, y)))
    | (6, [f, g, h, k]) => two (fn (r, s) => And (gives (f, x, r), And (gives (g, x, s),
        Or (And (Equal (r, s), gives (h, x, y)), And (Not (Equal (r, s)), gives (k, x, y))))))
    | (7, []) => two (fn (r, s) => And (Equal (x, Ordered (r, s)), And (In (Triple (r, s, y), gd), gives (r, s, y))))
    | _ => raise Fail "meaning_of: no form"
  fun meaning_formula m = case m of Is p => p | There_are (n, p) => some_sets n p
  (* for each form, with variables for the parts, x and y: if they are sets, then ((f, x, y) in ev) iff the meaning *)
  fun form_law (n, ts) =
    let
      val vars = ts @ [x, y]
      val names = List.map (fn Variable z => z | _ => raise Fail "form_law") vars
      val sets = List.map Set vars
      val known = List.map assume sets
      val m = meaning_of ((n, ts), x, y)
      val whole = gives (program n ts, x, y)
      val there = invert known ((n, ts), x, y) (meaning_formula m) (fn i => fn known => fn es =>
        let
          (* the facts about the primed variables, for the variables of the form *)
          fun moved p p' = Q.replace es (by known p') p
          val (x'', y'') = (primed x, primed y)
          fun g1 (f, x, y) (f0, x0, y0) = moved (gives (f, x, y)) (gives (f0, x0, y0))
          val y1 = List.last es
          val x1 = List.nth (es, List.length es - 2)
        in case (m, i) of
             (Is p, _) => (case n of 0 => Q.transitive y1 (turn x1) | _ => Q.transitive y1 (turn (hd es)))
           | (There_are (_, p), 2) => some_values (y1 :: g1 (f, x, r') (primed f, x'', r') :: g1 (g, x, s') (primed g, x'', s') :: known) [r', s'] p
           | (There_are (_, p), 3) => some_values (Q.transitive x1 (Q.equal [turn y1] (Ordered (r', s'), Ordered (y, s'))) :: known) [s'] p
           | (There_are (_, p), 4) => some_values (Q.transitive x1 (Q.equal [turn y1] (Ordered (r', s'), Ordered (r', y))) :: known) [r'] p
           | (There_are (_, p), 5) => some_values (g1 (f, x, r') (primed f, x'', r') :: g1 (g, r', y) (primed g, r', y'') :: known) [r'] p
           | (There_are (_, p), 6) => some_values (g1 (f, x, r') (primed f, x'', r') :: g1 (g, x, r') (primed g, x'', r') ::
               g1 (h, x, y) (primed h, x'', y'') :: Q.reflexive r' :: known) [r', r'] p
           | (There_are (_, p), 7) => some_values (g1 (f, x, r') (primed f, x'', r') :: g1 (g, x, s') (primed g, x'', s') ::
               g1 (k, x, y) (primed k, x'', y'') :: known) [r', s'] p
           | (There_are (_, p), 8) => some_values (x1 :: moved (In (Triple (p', a', y), gd)) (In (Triple (p', a', y''), gd)) ::
               g1 (p', a', y) (p', a', y'') :: known) [p', a'] p
           | _ => raise Fail "form_law"
        end)
      fun back rs known =
        let
          val set = program_set known (n, ts)
          fun all (x, y) = pair_set (program n ts, Ordered (x, y)) :: pair_set (x, y) :: set :: known
          fun from i values_here (x0, y0) more = by (closed_by results i values_here :: more @ all (x0, y0)) (gives (program n ts, x0, y0))
        in case (n, rs) of
             (0, _) => Q.replace [by known (Equal (y, x))] (from 0 [x] (x, x) []) whole
           | (1, _) => Q.replace [by known (Equal (y, c))] (from 1 [c, x] (x, c) []) whole
           | (2, [r, s]) => Q.replace [by known (Equal (y, Ordered (r, s)))] (from 2 [f, g, x, r, s] (x, Ordered (r, s)) [pair_set (r, s)]) whole
           | (3, [s]) => Q.replace [by known (Equal (x, Ordered (y, s)))] (from 3 [y, s] (Ordered (y, s), y) [pair_set (y, s)]) whole
           | (4, [r]) => Q.replace [by known (Equal (x, Ordered (r, y)))] (from 4 [r, y] (Ordered (r, y), y) [pair_set (r, y)]) whole
           | (5, [r]) => from 5 [f, g, x, r, y] (x, y) []
           | (6, [r, s]) =>
               let val e = Equal (r, s)
                   val same = discharge e (Q.replace [assume e] (by known (gives (g, x, s))) (gives (g, x, r)))
               in by (closed_by results 6 [f, g, h, k, x, r, y] :: closed_by results 7 [f, g, h, k, x, r, s, y] :: same :: all (x, y)) whole end
           | (7, [r, s]) => Q.replace [by known (Equal (x, Ordered (r, s)))] (from 8 [r, s, y] (Ordered (r, s), y) [pair_set (r, s)]) whole
           | _ => raise Fail "form_law" end
      val right = meaning_formula m
      val h = assume right
      val back = discharge right (case m of
          Is _ => back [] (h :: known)
        | There_are (k, p) => with_sets (List.take (["k.a", "k.b"], k)) p h known back)
    in close names (given sets (by [there, back] (Iff (whole, right)))) end
  val form_laws = List.map (fn form as (n, _) => (n, form_law form))
    [(0, []), (1, [c]), (2, [f, g]), (3, []), (4, []), (5, [f, g]), (6, [f, g, h, k]), (7, [])]

  (* from known facts and (f, x, y) in ev, for the form (n, ts): its meaning. The laws are about variables, the terms are put in *)
  fun law_for (n, ts) (x, y) = values (#2 (valOf (List.find (fn (m, _) => m = n) form_laws))) (ts @ [x, y])
  fun meaning_in known (form as (n, ts)) (x, y) = by (law_for form (x, y) :: known) (meaning_formula (meaning_of (form, x, y)))
  (* goal from the values that the meaning says exist: proof rs known. names: new variables *)
  fun with_meaning names known (form as (n, _)) (x, y) proof =
    case meaning_of (form, x, y) of
      Is _ => proof [] (meaning_in known form (x, y) :: known)
    | There_are (k, p) => with_sets (List.take (names, k)) p (meaning_in known form (x, y)) known proof

  (* ---- a program has at most one result ---- *)
  val one_result =
    let
      fun only (f, x) y = Forall ("z", Implies (Set z, Implies (gives (f, x, z), Equal (y, z))))
      fun body ts = case ts of [f, x, y] => only (f, x) y | _ => raise Fail "one_result"
      val (r1, s1) = (v "k.a", v "k.b")
      fun step (i, (form as (n, ts), x0, y0)) = fn known =>
        let
          val known = program_set known form :: pair_set (r, s) :: pair_set (p, a) :: known
          val more = assume (Set z) :: assume (gives (program n ts, x0, z)) :: known
          (* y is the only result of f for x, by the assumption of the induction *)
          fun same known (f, x, y) z = by (values (from_tuple body [f, x, y] known) [z] :: known) (Equal (y, z))
          fun turned known (f, x, z) e (x' : term) = Q.replace [e] (by known (gives (f, x, z))) (gives (f, x', z))
          val th = with_meaning ["k.a", "k.b"] more form (x0, z) (fn rs => fn known =>
            case i of
              0 => turn (by known (Equal (z, x))) | 1 => turn (by known (Equal (z, c)))
            | 2 => Q.transitive (Q.equal [same known (f, x, r) r1, same known (g, x, s) s1] (Ordered (r, s), Ordered (r1, s1))) (turn (by known (Equal (z, Ordered (r1, s1)))))
            | 3 => by (pair_parts (r, s) (z, r1) :: known) (Equal (r, z))
            | 4 => by (pair_parts (r, s) (r1, z) :: known) (Equal (s, z))
            | 5 => same (turned known (g, r1, z) (same known (f, x, r) r1) r :: known) (g, r, y) z
            | 6 => let val e = Q.transitive (turn (same known (f, x, r) r1)) (same known (g, x, r) s1)
                   in same (by (e :: known) (gives (h, x, z)) :: known) (h, x, y) z end
            | 7 => let val (e, e') = (same known (f, x, r) r1, same known (g, x, s) s1)
                       val back = discharge (Equal (r1, s1)) (Q.transitive e (Q.transitive (assume (Equal (r1, s1))) (turn e')))
                   in same (by (back :: known) (gives (k, x, z)) :: known) (k, x, y) z end
            | _ => let val e = by (pair_parts (p, a) (r1, s1) :: known) (And (Equal (p, r1), Equal (a, s1)))
                   in same (Q.replace [and_left e, and_right e] (by known (gives (r1, s1, z))) (gives (p, a, z)) :: known) (p, a, y) z end)
          val all = generalisation "z" (given [Set z, gives (program n ts, x0, z)] th)
        in to_tuple body [program n ts, x0, y0] known all end
      val th = over_tuples [f, x, y] results body (List.map step (ListPair.zip (List.tabulate (List.length forms, fn i => i), forms)))
      val hyps = List.map Set [f, x, y, z] @ [gives (f, x, y), gives (f, x, z)]
      val known = List.map assume hyps
    in close ["f", "x", "y", "z"] (given hyps
         (by (values (from_tuple body [f, x, y] (use (by known (gives (f, x, y))) (values th [Triple (f, x, y)]) :: known)) [z] :: known) (Equal (y, z)))) end

  (* ---- proofs about programs that run themselves. Let gd be a property of (f, (x, y)). If each (f, (x, y)) whose inner runs
     have the property has it too, then all results have it ---- *)
  val (all_results, t) = (v "ev'", v "t")
  val inside_gd = Forall ("t", Implies (In (t, ev), In (t, gd)))
  val recursion_v =
    let
      val every_run = I.assumed all_results (result_clauses AllSets)
      val property = ("t", In (t, ev))
      fun step (i, {variables, premises, result, ...} : Clauses.clause) = fn known =>
        let val inner = List.map (fn p => values (assume inside_gd) [p]) premises
        in by (closed_by results i (List.map v variables) :: inner @ known) (In (result, ev)) end
      val th = #induction every_run property (ListPair.mapEq (fn (goal, proof) => prove goal proof)
        (#goals every_run property, List.map step (ListPair.zip (List.tabulate (List.length clauses, fn i => i), clauses))))
      val th = by [values th [t], values (assume inside_gd) [t]] (Implies (In (t, all_results), In (t, gd)))
    in discharge inside_gd (generalisation "t" th) end

  (* and each result whose inner runs are in gd is a result *)
  val outer_v =
    let
      val every_run = I.assumed all_results (result_clauses AllSets)
      fun step (i, {variables, premises, result, ...} : Clauses.clause) = fn known =>
        let
          (* only the last clause uses it: its premise is a set *)
          fun in_all t = let val h = In (t, gd) in discharge h (is (In (t, AllSets))
            (by [N.member (t, AllSets), N.element_is_set (assume h), assume h] (In (t, AllSets)))) end
        in by (closed_by every_run i (List.map v variables) :: List.map in_all premises @ known) (In (result, all_results)) end
    in #induction results ("t", In (t, all_results)) (ListPair.mapEq (fn (goal, proof) => prove goal proof)
         (#goals results ("t", In (t, all_results)), List.map step (ListPair.zip (List.tabulate (List.length clauses, fn i => i), clauses)))) end

  (* ---- the classes for the variables ---- *)
  fun for_results th = generalisation "gd" (with_class (meaning ("ev", ResultsIn gd, clauses)) th)
  (* f, x, y, z: if they are sets, and y and z are results of the program f for x, then (y = z) *)
  val at_most_one_result = values (for_results one_result) [AllSets]
  (* gd: if each t in ResultsIn gd is in gd, then each t in Results is in gd *)
  val recursion = for_results (with_class (meaning ("ev'", Results, result_clauses AllSets)) recursion_v)

  (* gd: each t in ResultsIn gd is in Results *)
  val outer = for_results (with_class (meaning ("ev'", Results, result_clauses AllSets)) outer_v)

  (* a program F that runs itself: P (x, y) for each result y of F for x. The proof of P (x, y) may use, for each inner run of F
     for x' with the result y', that P (x', y'). F and P have no free variables with the names pr.x, pr.y, gd, ev.
     proof (x, y) known: known has (F is a set, x is a set, y is a set, (F, x, y) in ev, outside), and outside is the assumption
     that each t in ev is in Results. inner is the assumption
     (all x (all y (if they are sets, and (F, x, y) is in gd, then P (x, y)))). The theorem is
     (all x (all y (if they are sets, and y is a result of F for x, then P (x, y)))) *)
  fun by_recursion (F, F_set) P proof =
    let
      val (x, y, t) = (v "pr.x", v "pr.y", v "pr.t")
      fun all_in c = every ["pr.x", "pr.y"] (chain [Set x, Set y, In (Triple (F, x, y), c)] (P (x, y)))
      val inner = all_in gd
      val hyps = [Set x, Set y, gives (F, x, y)]
      val outside = Forall ("t", Implies (In (v "t", ev), In (v "t", Results)))
      val th = close ["pr.x", "pr.y"] (given hyps (is (P (x, y)) (proof (x, y) (assume inner) (F_set :: List.map assume (hyps @ [outside])))))
      (* other names, because t may have x and y *)
      val (x1, y1) = (v "pr.u", v "pr.w")
      fun body t = every ["pr.u", "pr.w"] (chain [Set x1, Set y1, Equal (t, Triple (F, x1, y1))] (P (x1, y1)))
      val good = Class ("pr.t", body t)
      fun member s = Q.replace [] (N.member (s, good)) (Iff (In (s, good), And (Set s, body s)))
      (* the assumption holds for this class *)
      val triple = Triple (F, x, y)
      val triple_in = In (triple, good)
      val holds = close ["pr.x", "pr.y"] (given [Set x, Set y, triple_in]
        (by [values (by [member triple, assume triple_in] (body triple)) [x, y], assume (Set x), assume (Set y), Q.reflexive triple] (P (x, y))))
      val th = values (for_results (discharge outside (discharge inner th))) [good]
      val results = ResultsIn good
      val th = use (is (case statement th of Implies (h, _) => h | _ => raise Fail "by_recursion") (values outer [good])) th
      val th = use (is (case statement th of Implies (h, _) => h | _ => raise Fail "by_recursion") holds) th
      val th = is (all_in results) th
      val h = In (t, results)
      val e = Equal (t, triple)
      val inside = close ["pr.x", "pr.y"] (given [Set x, Set y, e]
        (by [values th [x, y], assume (Set x), assume (Set y), Q.replace [turn (assume e)] (assume h) (In (triple, results))] (P (x, y))))
      val all = is (Forall ("t", Implies (In (v "t", results), In (v "t", good))))
        (generalisation "pr.t" (discharge h (by [member t, is (Set t) (N.element_is_set (assume h)), is (body t) inside] (In (t, good)))))
      val rec_law = values recursion [good]
      val rec_law = use (is (case statement rec_law of Implies (h, _) => h | _ => raise Fail "by_recursion") all) rec_law
      val y_in = In (triple, Results)
    in close ["pr.x", "pr.y"] (given [Set x, Set y, y_in]
         (by [use (assume y_in) (values rec_law [triple]), values holds [x, y], assume (Set x), assume (Set y)] (P (x, y)))) end
end;
