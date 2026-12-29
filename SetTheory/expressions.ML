(* theory_chain/SetTheory/expressions.ML: codes of formulas with class terms, and the coded rules of Stage04 (2.10 in
   ../STEPS.txt). Load after leibniz.ML. Untrusted: each step is made by S.

   The definitions are those of ../Stage00/workshop/class_terms/logic.ML, whose comments say what each relation models and when it
   must fail. u is the class of the codes of variables of Stage04. An expression is a formula or a term. Its kind is the code F or
   T. A term is a variable or a class term {i | p}. The code of a variable, as a term, is the variable. *)
structure ExpressionNames =
struct
  local
    open Terms Names Symbols CodeNames QuantifierNames SequentNames ReplacementNames LeibnizNames
    val v = Variable
    val (i, j, k, p, q, r, l, m) = (v "i", v "j", v "k", v "p", v "q", v "r", v "l", v "m")
    val (a, b, a', b', p', q', s) = (v "a", v "b", v "a'", v "b'", v "p'", v "q'", v "s")
    fun ins c ts = List.map (fn t => In (t, c)) ts
    fun all_of [p] = p | all_of (p :: ps) = And (p, all_of ps) | all_of [] = Not False
    (* each clause says first that its variables are sets: only sets have codes *)
    fun clause xs side premises result : Clauses.clause =
      {variables = xs, side = all_of (List.map (fn x => Set (v x)) xs @ side), premises = premises, result = result}
    fun differ (s, t) = Not (Equal (s, t))
  in
    val (F, T) = (Bottom, Nil)
    (* codes of (p and q), (exists i p), and "i is a set" with the bound variable k *)
    fun Conj (p, q) = Negation (To (p, Negation q))
    fun Some (i, p) = Negation (All (i, Negation p))
    fun IsSet k i = Some (k, Member (i, k))
    (* ((i in {i | p}) iff (i is a set and p)) is Both (a, c), if a, b and c are as follows. This code, written with i, k and p only, is
       a term with 1.7 million signs, so the parts have names *)
    fun class_law_parts (k, i, p) (a, b, c) = [Equal (a, Member (i, Abstract (i, p))), Equal (b, IsSet k i), Equal (c, Conj (b, p))]

    (* (kind, x): x is an expression of this kind *)
    fun expression_clauses u =
      [clause [] [] [] (Ordered (F, Bottom)),
       clause ["a", "b"] [] [Ordered (T, a), Ordered (T, b)] (Ordered (F, Member (a, b))),
       clause ["p", "q"] [] [Ordered (F, p), Ordered (F, q)] (Ordered (F, To (p, q))),
       clause ["i", "p"] (ins u [i]) [Ordered (F, p)] (Ordered (F, All (i, p))),
       clause ["i"] (ins u [i]) [] (Ordered (T, i)),
       clause ["i", "p"] (ins u [i]) [Ordered (F, p)] (Ordered (T, Abstract (i, p)))]
    (* (i, (kind, x)): the variable i is not free in the expression x. ex: the class of expressions *)
    fun absent_clauses (u, ex) =
      let fun rule xs side premises result =
            clause ("i" :: xs) (In (i, u) :: side) (List.map (fn (k, x) => Triple (i, k, x)) premises) (Triple (i, #1 result, #2 result))
      in [rule [] [] [] (F, Bottom),
          rule ["a", "b"] [] [(T, a), (T, b)] (F, Member (a, b)),
          rule ["p", "q"] [] [(F, p), (F, q)] (F, To (p, q)),
          rule ["p"] [In (Ordered (F, p), ex)] [] (F, All (i, p)),
          rule ["j", "p"] (ins u [j]) [(F, p)] (F, All (j, p)),
          rule ["j"] (ins u [j] @ [differ (j, i)]) [] (T, j),
          rule ["p"] [In (Ordered (F, p), ex)] [] (T, Abstract (i, p)),
          rule ["j", "p"] (ins u [j]) [(F, p)] (T, Abstract (j, p))] end
    (* (s, (i, (kind, (x, y)))): y is x[s/i], and the term s is free for i in x. nx: the class for absent *)
    fun put_clauses (u, ex, nx) =
      let
        fun rule xs side premises (kind, x, y) =
          clause (["s", "i"] @ xs) ([In (Ordered (T, s), ex), In (i, u)] @ side)
            (List.map (fn (kind, x, y) => Fivefold (s, i, kind, x, y)) premises) (Fivefold (s, i, kind, x, y))
        val not_captured = ins u [j] @ [differ (j, i), In (Triple (j, T, s), nx)]
      in [rule ["k", "p"] [In (Triple (i, k, p), nx)] [] (k, p, p),
          rule [] [] [] (T, i, s),
          rule ["a", "b", "a'", "b'"] [] [(T, a, a'), (T, b, b')] (F, Member (a, b), Member (a', b')),
          rule ["p", "q", "p'", "q'"] [] [(F, p, p'), (F, q, q')] (F, To (p, q), To (p', q')),
          rule ["j", "p", "p'"] not_captured [(F, p, p')] (F, All (j, p), All (j, p')),
          rule ["j", "p", "p'"] not_captured [(F, p, p')] (T, Abstract (j, p), Abstract (j, p'))] end
    (* the formulas of Stage04 without class terms are formula_clauses u. The formulas: the class f4 of all sets x with
       (F, x) in ex. The lists of them, and "occurs in", are those of natural.ML for this class *)
    local val formulas = symbol "f4" ["ex"] (Class ("x", And (Set (v "x"), In (Ordered (F, v "x"), v "ex"))))
    in fun FormulasIn ex = formulas [ex] end
    fun absent_in_all (f4, oc, nx) (i, l) = each_formula f4 l oc (In (Triple (i, F, v "seq.x"), nx))
    (* the code of a class term is not in u: so a term is a variable or a class term, not both *)
    fun no_class_is_a_variable (u, ex) =
      Forall ("i", Forall ("p", Implies (In (i, u), Implies (Set p, Implies (In (Ordered (F, p), ex), Not (In (Abstract (i, p), u)))))))
    (* (l, x): x is provable from the assumptions in the list l, by the rules in ../Stage04/kernel.ML. old: the formulas without class
       terms. th: the logic of Stage03 *)
    fun stage04_clauses (u, f4, nx, sx, old, ls, oc, th) =
      let fun axiom xs side x = clause ("l" :: xs) (In (l, ls) :: side) [] (Ordered (l, x))
      in [axiom ["p"] (ins old [p] @ [In (Ordered (Nil, p), th)]) p,
          axiom ["p", "q"] (ins f4 [p, q]) (To (p, To (q, p))),
          axiom ["p", "q", "r"] (ins f4 [p, q, r]) (To (To (p, To (q, r)), To (To (p, q), To (p, r)))),
          axiom ["p"] (ins f4 [p]) (To (Negation (Negation p), p)),
          axiom ["a", "i", "p", "q"] [In (Fivefold (a, i, F, p, q), sx)] (To (All (i, p), q)),
          axiom ["i", "p", "q"] (ins u [i] @ ins f4 [q] @ [In (Triple (i, F, p), nx)]) (To (All (i, To (p, q)), To (p, All (i, q)))),
          axiom ["i", "k", "p", "a", "b", "c"] (ins u [i, k] @ [differ (k, i)] @ ins f4 [p] @ [Set a, Set b, Set (v "c")] @
            class_law_parts (k, i, p) (a, b, v "c")) (Both (a, v "c")),
          axiom ["p"] [In (Ordered (p, l), oc)] p,
          clause ["l", "p", "q"] [] [Ordered (l, p), Ordered (l, To (p, q))] (Ordered (l, q)),
          clause ["l", "i", "p"] (ins u [i] @ [absent_in_all (f4, oc, nx) (i, l)]) [Ordered (l, p)] (Ordered (l, All (i, p))),
          clause ["l", "p", "q"] (ins f4 [p]) [Ordered (Cons (p, l), q)] (Ordered (l, To (p, q))),
          clause ["l", "m", "p"] (ins ls [m] @ [contained (f4, oc) (l, m)]) [Ordered (l, p)] (Ordered (m, p))] end

    local
      val (u, ex, nx, f4, sx, old, ls, oc, th) = (v "u", v "ex", v "nx", v "f4", v "sx", v "old", v "ls", v "oc", v "th")
      val expressions = symbol "expressions" ["u"] (Clauses.Least (expression_clauses u))
      val absent = symbol "absent" ["u", "ex"] (Clauses.Least (absent_clauses (u, ex)))
      val put = symbol "put" ["u", "ex", "nx"] (Clauses.Least (put_clauses (u, ex, nx)))
      val stage04 = symbol "stage04" ["u", "f4", "nx", "sx", "old", "ls", "oc", "th"] (Clauses.Least (stage04_clauses (u, f4, nx, sx, old, ls, oc, th)))
    in
      fun Expressions u = expressions [u]
      fun AbsentFor (u, ex) = absent [u, ex]
      fun PutFor (u, ex, nx) = put [u, ex, nx]
      fun Stage04Proofs (u, f4, nx, sx, old, ls, oc, th) = stage04 [u, f4, nx, sx, old, ls, oc, th]
    end
    (* for the variables of Stage04 in u, those of Stage03 in w, and the axioms s of set theory *)
    fun Absent u = AbsentFor (u, Expressions u)
    fun Put u = PutFor (u, Expressions u, Absent u)
    fun Formulas4 u = FormulasIn (Expressions u)
    fun Stage04Theorems (u, w) s =
      let val f4 = Formulas4 u
      in Stage04Proofs (u, f4, Absent u, Put u, QFormulas u, Lists f4, Occurs (f4, Lists f4), Stage03Theorems w s) end
  end
end;

(* the rules for these relations. Not sealed: the later files use its parts *)
functor Expressions4 (structure Before : STAGE03 structure S : STAGE04 where type stage03 = Before.theorem
                      val definitions : Kernel.theorem list) =
struct
  structure M = Natural (structure Before = Before structure S = S val definitions = definitions)
  open Terms S M.H.Tools.Rules M Names M.H QuantifierNames SequentNames ReplacementNames LeibnizNames ExpressionNames
  val (u, ex, nx, sx) = (v "u", v "ex", v "nx", v "sx")
  val (a, b, k, p', q', a', b') = (v "a", v "b", v "k", v "p'", v "q'", v "a'", v "b'")
  val expressions = I.assumed ex (expression_clauses u)
  val absent = I.assumed nx (absent_clauses (u, ex))
  val put = I.assumed sx (put_clauses (u, ex, nx))
  fun differ (s, t) = Not (Equal (s, t))
  (* ---- codes as they are written: the kind of a code, and its parts ---- *)
  local
    (* the values of the variables xs with which the pattern is the term t *)
    fun match xs (pattern, t) found =
      case (pattern, t) of
        (Variable x, _) =>
          if List.exists (fn y => y = x) xs then
            (case List.find (fn (y, _) => y = x) found of
               SOME (_, t') => if t = t' then SOME found else NONE
             | NONE => SOME ((x, t) :: found))
          else if t = pattern then SOME found else NONE
      | (Class (x, p), Class (y, q)) => if x = y then match_formula xs (p, q) found else NONE
      | _ => NONE
    and match_formula xs (p, q) found =
      case (p, q) of
        (False, False) => SOME found
      | (In (s, t), In (s', t')) => Option.mapPartial (match xs (t, t')) (match xs (s, s') found)
      | (Implies (r, s), Implies (r', s')) => Option.mapPartial (match_formula xs (s, s')) (match_formula xs (r, r') found)
      | (Defined (d, ss), Defined (d', ts)) =>
          if d = d' then ListPair.foldlEq (fn (s, t, found) => Option.mapPartial (match xs (s, t)) found) (SOME found) (ss, ts) else NONE
      | (Forall (x, r), Forall (y, r')) => if x = y then match_formula xs (r, r') found else NONE
      | _ => NONE
  in
    fun pattern (xs, code) =
      let val ys = List.map (fn x => "?" ^ x) xs
      in (ys, List.foldl (fn ((x, y), c) => substitute_in_term (Variable y, x, c)) code (ListPair.zip (xs, ys))) end
    fun parts_by (ys, code) t =
      Option.map (fn found => List.map (fn y => #2 (valOf (List.find (fn (z, _) => z = y) found))) ys) (match ys (code, t) [])
    val patterns = List.map (fn (name, xs, code, i, _) => (name, i, pattern (xs, code))) kinds
    val pair = pattern (["s", "t"], Ordered (v "s", v "t"))
    fun view t =
      case List.mapPartial (fn (name, i, p) => Option.map (fn ts => (name, i, ts)) (parts_by p t)) patterns of
        found :: _ => SOME found | [] => NONE
    fun split_pair t = case parts_by pair t of SOME [s, t] => (s, t) | _ => raise Fail "split_pair"
  end
  (* t is a set, by the theorems known about the variables in it *)
  fun code_is_set known t =
    case view t of
      SOME (_, i, ts) => by (code_set i ts :: List.map (code_is_set known) ts) (Set t)
    | NONE => by known (Set t)
  (* what follows from the equation e between two codes: SOME equations, for the parts that are not codes, or NONE and falsity *)
  datatype result = Clash of theorem | Equations of theorem list
  fun solve known (s, t, e) =
    if s = t then Equations [] else
    case (view s, view t) of
      (SOME (n, i, ss), SOME (n', i', ts)) =>
        let val sets = List.map (code_is_set known) (ss @ ts)
        in
          if i = i' then
            let
              val th = if List.null ss then e else by (values (law_named n) (ss @ ts) :: e :: sets) (conjunction (ListPair.zipEq (ss, ts)))
              fun parts th [_] = [th] | parts th (_ :: more) = and_left th :: parts (and_right th) more | parts _ [] = []
            in all_of known (ListPair.zipEq (ListPair.zipEq (ss, ts), parts th ss)) end
          else if i < i' then Clash (by (values (law_named (n ^ " and " ^ n')) (ss @ ts) :: e :: sets) False)
          else Clash (by (values (law_named (n' ^ " and " ^ n)) (ts @ ss) :: Q.symmetric e :: sets) False)
        end
    | _ => Equations [e]
  and all_of known [] = Equations []
    | all_of known (((s, t), e) :: more) =
        (case solve known (s, t, e) of
           Clash th => Clash th
         | Equations es => (case all_of known more of Clash th => Clash th | Equations es' => Equations (es @ es')))
  and conjunction [(s, t)] = Equal (s, t) | conjunction ((s, t) :: more) = And (Equal (s, t), conjunction more) | conjunction [] = Not False
  and law_named name = #2 (valOf (List.find (fn (n, _) => n = name) (C.equal_parts @ C.different)))

  (* if the tuple ts is in the relation, it comes from one of its clauses. proof n h es: the goal for the n-th clause, from the
     premises h of the clause and the equations es between the variables. Cases that are impossible for the codes are left out.
     The variables of the clause have the names x'. known: the terms in ts are sets *)
  fun invert (relation : I.definition) (clauses : Clauses.clause list) ts goal known proof =
    I.by_cases relation clauses (tuple ts) goal (fn n => fn h =>
      let
        val result = #result (Clauses.renamed (fn x => x ^ "'") (List.nth (clauses, n)))
        fun parts 1 t = [t]
          | parts n t = let val (s, t') = split_pair t in s :: parts (n - 1) t' end
        val rs = parts (List.length ts) result
        val known = h :: known
        val whole = tuple_parts ts rs @ tuple_sets ts @ tuple_sets rs @ List.map (code_is_set known) (ts @ rs) @ [h]
        val equal = List.map (fn (t, r) => ((t, r), by whole (Equal (t, r)))) (ListPair.zipEq (ts, rs))
      in case all_of known equal of
           Clash th => by [th] goal
         | Equations es => proof n known es
      end)

  (* ---- in the relations absent and put, the arguments are expressions ---- *)
  fun is_a kind t = In (Ordered (kind, t), ex)
  (* the clause n of a relation, with these values, from the premises known. result: a tuple *)
  fun clause_of relation n ts result known =
    by (closed_by relation n ts :: tuple_sets result @ List.map (code_is_set known) (ts @ result) @ known) (In (tuple result, #class relation))
  val absent_is_expression =
    let
      fun body ts = case ts of [_, k, x] => is_a k x | _ => raise Fail "absent"
      fun step premises n ts (kind, x) known =
        let
          val known = known @ List.map (fn (k, x) => from_tuple body [i, k, x] (code_is_set known k :: code_is_set known x :: known)) premises
        in to_tuple body [i, kind, x] (List.map (code_is_set known) [i, kind, x]) (clause_of expressions n ts [kind, x] known) end
    in over_tuples [i, k, x] absent body
      [step [] 0 [] (F, Bottom), step [(T, a), (T, b)] 1 [a, b] (F, Member (a, b)), step [(F, p), (F, q)] 2 [p, q] (F, To (p, q)),
       step [] 3 [i, p] (F, All (i, p)), step [(F, p)] 3 [j, p] (F, All (j, p)), step [] 4 [j] (T, j),
       step [] 5 [i, p] (T, Abstract (i, p)), step [(F, p)] 5 [j, p] (T, Abstract (j, p))] end
  (* from a premise (i, k, x) in the class absent: x is an expression of the kind k. known: they are sets *)
  fun absent_to_expression known (i, k, x) =
    from_tuple (fn [_, k, x] => is_a k x | _ => raise Fail "absent") [i, k, x]
      (use (by known (In (Triple (i, k, x), nx))) (values absent_is_expression [Triple (i, k, x)]) :: List.map (code_is_set known) [i, k, x] @ known)
  val put_is_expression =
    let
      fun body ts = case ts of [s, i, k, x, y] => And (is_a k x, And (is_a k y, And (is_a T s, In (i, u)))) | _ => raise Fail "put"
      fun step premises two known =
        let
          val known = known @ List.map (fn (k, x, y) => from_tuple body [s, i, k, x, y]
            (List.map (code_is_set known) [k, x, y] @ known)) premises
          val (kind, (x, one), (y, two)) = two known
        in to_tuple body [s, i, kind, x, y] (List.map (code_is_set known) [s, i, kind, x, y]) (by (one :: two :: known) (body [s, i, kind, x, y])) end
      fun both kind n (ts, x) (ts', y) known = (kind, (x, clause_of expressions n ts [kind, x] known), (y, clause_of expressions n ts' [kind, y] known))
      fun unchanged known =
        let val th = absent_to_expression known (i, k, p)
        in (k, (p, th), (p, th)) end
    in over_tuples [s, i, k, x, y] put body
      [step [] unchanged,
       step [] (fn known => (T, (i, clause_of expressions 4 [i] [T, i] known), (s, by known (is_a T s)))),
       step [(T, a, a'), (T, b, b')] (both F 1 ([a, b], Member (a, b)) ([a', b'], Member (a', b'))),
       step [(F, p, p'), (F, q, q')] (both F 2 ([p, q], To (p, q)) ([p', q'], To (p', q'))),
       step [(F, p, p')] (both F 3 ([j, p], All (j, p)) ([j, p'], All (j, p'))),
       step [(F, p, p')] (both T 5 ([j, p], Abstract (j, p)) ([j, p'], Abstract (j, p')))] end
  (* falsity from an equation in es between a variable in u and the code of a class term. known: this variable is in u, and i in u
     and (F, p) in ex for the class term {i | p} *)
  val no_class = no_class_is_a_variable (u, ex)
  fun class_or_variable known es =
    let
      fun one e =
        let
          val (s, t) = Q.sides e
          fun clash (s, t) e =                             (* s is the class term *)
            case view s of
              SOME ("class", _, [i, p]) => SOME (by [values (assume no_class) [i, p], by known (In (i, u)), code_is_set known p, by known (is_a F p),
                Q.replace [Q.symmetric e] (by known (In (t, u))) (In (s, u))] False)
            | _ => NONE
        in case clash (s, t) e of SOME th => SOME th | NONE => clash (t, s) (Q.symmetric e) end
    in case List.mapPartial one es of th :: _ => th | [] => raise Fail "class_or_variable: no such equation" end
end;
