(* theory_chain/SetTheory/natural.ML: the coded logic of Stage01, and tools for proofs about it in Stage04. Load after
   quantifiers.ML. Untrusted: each step is made by S.

   The definitions are those of ../Stage00/workshop/deduction/logic.ML. *)
structure SequentNames =
struct
  local
    open Terms Names Symbols CodeNames QuantifierNames
    val v = Variable
    val (i, p, q, r, l, m) = (v "i", v "p", v "q", v "r", v "l", v "m")
    fun all_of ps = case List.rev ps of last :: rest => List.foldl And last rest | [] => Not False
    fun clause xs side premises result : Clauses.clause = {variables = xs, side = all_of side, premises = premises, result = result}
    fun ins c ts = List.map (fn t => In (t, c)) ts
    val x = "seq.x"
  in
    (* finite lists of formulas *)
    fun list_clauses f = [clause [] [] [] Nil, clause ["p", "l"] (ins f [p]) [l] (Cons (p, l))]
    (* (x, l): the formula x occurs in the list l. ls: the class of lists *)
    fun occurs_clauses (f, ls) =
      [clause ["p", "l"] (ins f [p] @ ins ls [l]) [] (Ordered (p, Cons (p, l))),
       clause ["p", "q", "l"] (ins f [p, q] @ ins ls [l]) [Ordered (p, l)] (Ordered (p, Cons (q, l)))]
    (* each formula in l is in m, and: the variable i is free in no formula in l. f: the class of formulas. oc, nf: the classes
       "occurs in", "not free" *)
    fun each_formula f l oc p = Forall (x, Implies (In (v x, f), Implies (In (Ordered (v x, l), oc), p)))
    fun contained (f, oc) (l, m) = each_formula f l oc (In (Ordered (v x, m), oc))
    fun free_in_none (f, oc, nf) (i, l) = each_formula f l oc (In (Ordered (i, v x), nf))
    (* (l, x): x is provable from the assumptions in the list l, by the rules in ../Stage01/kernel.ML. s: the axioms of set
       theory. The first six clauses are the axioms of Stage00 *)
    fun sequent_clauses (w, f, nf, ff, su) (ls, oc, s) =
      let
        fun at_list ({variables, side, premises, result} : Clauses.clause) : Clauses.clause =
          {variables = "l" :: variables, side = And (In (l, ls), side), premises = premises, result = Ordered (l, result)}
        val all = proof_clauses (w, f, nf, ff, su) (s, w)
      in List.map at_list (List.take (all, 4) @ [List.nth (all, 5), List.nth (all, 6)]) @
         [clause ["l", "p"] (ins ls [l] @ ins f [p] @ [In (Ordered (p, l), oc)]) [] (Ordered (l, p)),
          clause ["l", "p", "q"] (ins ls [l] @ ins f [p, q]) [Ordered (l, p), Ordered (l, To (p, q))] (Ordered (l, q)),
          clause ["l", "i", "p"] (ins ls [l] @ ins w [i] @ ins f [p] @ [free_in_none (f, oc, nf) (i, l)]) [Ordered (l, p)] (Ordered (l, All (i, p))),
          clause ["l", "p", "q"] (ins ls [l] @ ins f [p, q]) [Ordered (Cons (p, l), q)] (Ordered (l, To (p, q))),
          clause ["l", "m", "p"] (ins ls [l, m] @ ins f [p] @ [contained (f, oc) (l, m)]) [Ordered (l, p)] (Ordered (m, p))] end
    (* (l, (x, y)): the translation: y is (an -> (... -> (a1 -> x))) for the list l = a1, ..., an *)
    fun implication_clauses (f, ls) =
      [clause ["p"] (ins f [p]) [] (Triple (Nil, p, p)),
       clause ["p", "l", "q", "r"] (ins f [p] @ ins ls [l] @ ins f [q, r]) [Triple (l, To (p, q), r)] (Triple (Cons (p, l), q, r))]

    local
      val (w, f, nf, ff, su, ls, oc, s) = (v "w", v "f", v "nf", v "ff", v "su", v "ls", v "oc", v "s")
      val lists = symbol "lists" ["f"] (Clauses.Least (list_clauses f))
      val occurs = symbol "occurs" ["f", "ls"] (Clauses.Least (occurs_clauses (f, ls)))
      val sequents = symbol "sequents" ["w", "f", "nf", "ff", "su", "ls", "oc", "s"] (Clauses.Least (sequent_clauses (w, f, nf, ff, su) (ls, oc, s)))
      val implication = symbol "implication" ["f", "ls"] (Clauses.Least (implication_clauses (f, ls)))
    in
      fun Lists f = lists [f]
      fun Occurs (f, ls) = occurs [f, ls]
      fun Sequents (w, f, nf, ff, su) (ls, oc, s) = sequents [w, f, nf, ff, su, ls, oc, s]
      fun Implication (f, ls) = implication [f, ls]
    end
    (* the logic of Stage01, and the translation, for the formulas with variables from w *)
    fun Stage01Theorems w s =
      let val f = QFormulas w
          val ls = Lists f
      in Sequents (w, f, NotFree w, FreeFor (w, f, NotFree w), Substitution (w, f)) (ls, Occurs (f, ls), s) end
    fun Translated w = Implication (QFormulas w, Lists (QFormulas w))
  end
end;

functor Natural (structure Before : STAGE03 structure S : STAGE04 where type stage03 = Before.theorem
                 val definitions : Kernel.theorem list) =
struct
  structure H = Hilbert (structure Before = Before structure S = S val definitions = definitions)
  structure C = Codes (structure Before = Before structure S = S val definitions = definitions)
  structure X = Relations (structure Before = Before structure S = S val definitions = definitions)
  structure I = Inductive (structure Before = Before structure S = S val definitions = definitions)
  open Terms S Names H QuantifierNames SequentNames
  val (nf, ff, su, s, ls, oc, sq) = (v "nf", v "ff", v "su", v "s", v "ls", v "oc", v "sq")
  val (j, r, l, m) = (v "j", v "r", v "l", v "m")
  (* names with k. are for variables of the statements that are proved by induction. No clause uses them *)
  val (x, y, z) = (v "k.x", v "k.y", v "k.z")
  val base = (w, f, nf, ff, su)
  fun formula_in t = In (t, f)
  fun list_in t = In (t, ls)

  (* ---- sets ---- *)
  fun code_set n ts = values (List.nth (C.sets, n)) ts
  fun set_from c t = discharge (In (t, c)) (N.element_is_set (assume (In (t, c))))
  (* for variables in f, ls or w: they are sets *)
  fun sets_of ts = List.concat (List.map (fn t => [set_from f t, set_from ls t, set_from w t]) ts)
  (* two laws for pairs, first for variables: so the names of bound variables are changed only once *)
  val pair_is_set = is (every ["s", "t"] (chain [Set (v "s"), Set (v "t")] (Set (Ordered (v "s", v "t")))))
    (close ["s", "t"] (N.ordered_is_set (v "s", v "t")))
  val equal_pairs =
    let val (s, t, s', t') = (v "s", v "t", v "s'", v "t'")
    in is (every ["s", "t", "s'", "t'"] (chain [Set s, Set t, Set s', Set t', Equal (Ordered (s, t), Ordered (s', t'))]
         (And (Equal (s, s'), Equal (t, t'))))) (close ["s", "t", "s'", "t'"] (values X.ordered_equal [s, t, s', t'])) end
  fun pair_set (s, t) = values pair_is_set [s, t]
  fun pair_parts (s, t) (s', t') = values equal_pairs [s, t, s', t']
  fun triple_set (s, t, r) = [pair_set (t, r), pair_set (s, Ordered (t, r))]
  (* the parts of equal triples of sets *)
  fun triple_parts (s, t, r) (s', t', r') =
    [pair_set (t, r), pair_set (t', r'), pair_parts (s, Ordered (t, r)) (s', Ordered (t', r')), pair_parts (t, r) (t', r')]
  fun codes_law name ts = values (#2 (valOf (List.find (fn (n, _) => n = name) (C.equal_parts @ C.different)))) ts
  fun turned (s, t) = discharge (Equal (s, t)) (Q.symmetric (assume (Equal (s, t))))
  (* ---- induction over a relation: a class of tuples (t1, (t2, ... tn)) of sets. body: a property of a list [t1, ..., tn] ---- *)
  fun tuple [t] = t | tuple (t :: ts) = Ordered (t, tuple ts) | tuple [] = raise Fail "tuple"
  fun places ts = List.tabulate (List.length ts, fn n => "k.n" ^ Int.toString n)
  fun of_tuple body ts z =                                 (* only the length of ts is used *)
    let val ks = places ts
        val vs = List.map v ks
    in every ks (chain (List.map Set vs @ [Equal (z, tuple vs)]) (body vs)) end
  fun tuple_sets [_] = [] | tuple_sets (t :: ts) = pair_set (t, tuple ts) :: tuple_sets ts | tuple_sets [] = []
  (* if two tuples of sets are equal, then their parts are equal *)
  fun tuple_parts (s :: s' :: ss) (t :: t' :: ts) = pair_parts (s, tuple (s' :: ss)) (t, tuple (t' :: ts)) :: tuple_parts (s' :: ss) (t' :: ts)
    | tuple_parts _ _ = []
  (* th: body ts. known: each t is a set *)
  fun to_tuple body ts known th =
    let
      val ks = places ts
      val vs = List.map v ks
      val hyps = List.map Set vs @ [Equal (tuple ts, tuple vs)]
      val all = tuple_parts ts vs @ tuple_sets ts @ tuple_sets vs @ List.map assume hyps @ known
      val equal = List.map (fn (t, k) => by all (Equal (t, k))) (ListPair.zipEq (ts, vs))
    in close ks (given hyps (Q.replace equal th (body vs))) end
  fun from_tuple body ts known =
    let val h = by known (of_tuple body ts (tuple ts))
    in by (values h ts :: Q.reflexive (tuple ts) :: sets_of ts @ known) (body ts) end
  (* length: a list with as many elements as the tuples have *)
  fun over_tuples length (relation : I.definition) body steps =
    let val property = ("z", of_tuple body length (v "z"))
    in #induction relation property (ListPair.mapEq (fn (goal, step) => prove goal step) (#goals relation property, steps)) end

  (* ---- the classes for the variables ---- *)
  fun without [] th = th
    | without (h :: hs) th = (case statement th of Implies (p, _) => without hs (use (is p h) th) | _ => raise Fail "without")
  (* class is the least class with these clauses *)
  type meaning = {name : variable, class : term, clauses : Clauses.clause list, facts : theorem list}
  fun with_class ({name = c, class, clauses, facts} : meaning) th =
    without facts (values (generalisation c (given (Clauses.hypotheses (v c) clauses) th)) [class])
  fun meaning (c, class, clauses) : meaning = {name = c, class = class, clauses = clauses, facts = I.defined class clauses}

  (* ---- proofs in Stage01 from a list l: the rules of hilbert.ML for the formulas x with (l, x) in sq. closed: the theorems that
     sq is closed under sequent_clauses. known: l is a list ---- *)
  fun at_list closed l known =
    let
      (* the numbers of the clauses in sequent_clauses *)
      fun rule i ts result premises =
        by (values (List.nth (closed, List.nth ([0, 1, 2, 3, 7, 4, 5, 8], i))) (l :: ts) :: pair_set (l, term result) ::
            set_of (formula known result) :: sets_of [l] @ premises @ known) (In (Ordered (l, term result), sq))
    in logic_with rule known end
  fun proves l c = In (Ordered (l, c), sq)
  (* the class of the definition d is contained in the class target. closed: target is closed under the first clauses of d. others:
     the proofs for the other clauses, from their premises *)
  fun inclusion (d : I.definition) target closed others =
    let
      val property = ("z", In (v "z", target))
      fun variables_before (Forall (x, p)) = x :: variables_before p | variables_before _ = []
      fun last (Forall (_, p)) = last p | last (Implies (_, p)) = last p | last p = p
      fun steps [] [] [] = []
        | steps (goal :: goals) (th :: ths) others =
            prove goal (fn known => by (values th (List.map v (variables_before goal)) :: known) (last goal)) :: steps goals ths others
        | steps (goal :: goals) [] (proof :: others) = prove goal proof :: steps goals [] others
        | steps _ _ _ = raise Fail "inclusion: one proof for each clause"
    in #induction d property (steps (#goals d property) closed others) end

  (* ---- quantifiers. From here on the classes f, nf, ff, su have the clauses of quantifiers.ML ---- *)
  val formulas = I.assumed f (formula_clauses w)
  val not_free = I.assumed nf (not_free_clauses (w, f))
  val free_for_class = I.assumed ff (free_for_clauses (w, f, nf))
  val substitution = I.assumed su (substitution_clauses (w, f))
  fun closed_by (d : I.definition) n ts = values (List.nth (#closed d, n)) ts
  (* the variable i is not free in (all i p) *)
  fun bound_not_free known (i, p) =
    by (closed_by not_free 3 [i, p] :: set_of (by known (In (All (i, p), f))) :: pair_set (i, All (i, p)) :: sets_of [i] @ known)
      (In (Ordered (i, All (i, p)), nf))
  (* for each formula z and variable x: x is free for x in z, and z[x/x] is z *)
  val itself_for_itself =
    let
      val z = v "z"
      fun both t = And (In (Triple (x, x, t), ff), In (Quadruple (x, x, t, t), su))
      val property = ("z", Forall ("k.x", Implies (In (x, w), both z)))
      fun step proof known =
        let val h = In (x, w)
            fun at_x t = values (by known (Forall ("k.x", Implies (h, both t)))) [x]
        in generalisation "k.x" (discharge h (proof at_x (assume h :: sets_of [x] @ known))) end
      (* the theorem from the clauses with numbers m and n of the two relations *)
      fun finish known c (m, ms) (n, ns) =
        let val t = term c
        in by (closed_by free_for_class m ms :: closed_by substitution n ns :: set_of (formula known c) :: tuple_sets [x, x, t] @
               tuple_sets [x, x, t, t] @ known) (both t) end
      val (cp, cq) = (V p, V q)
    in #induction formulas property (ListPair.mapEq (fn (goal, proof) => prove goal (step proof)) (#goals formulas property,
      [fn _ => fn known => finish known B (0, [x, x]) (0, [x, x]),
       fn _ => fn known =>
         let val t = Member (i, j)
             val known = code_set 3 [i, j] :: sets_of [i, j] @ known
         in by (closed_by free_for_class 1 [x, x, i, j] :: closed_by substitution 1 [x, x, i, j, i, j] :: Q.reflexive i :: Q.reflexive j ::
                tuple_sets [x, x, t] @ tuple_sets [x, x, t, t] @ known) (both t) end,
       fn at_x => fn known => finish (at_x p :: at_x q :: known) (T (cp, cq)) (2, [x, x, p, q]) (2, [x, x, p, q, p, q]),
       fn at_x => fn known =>
         let
           val known = at_x p :: known
           val e = Equal (x, i)
           val same = finish (bound_not_free (formula known (A (x, cp)) :: known) (x, p) :: known) (A (x, cp)) (3, [x, x, x, p]) (3, [x, x, p])
           val same = discharge e (Q.replace [assume e] same (both (All (i, p))))
           val turn = discharge (Equal (i, x)) (Q.symmetric (assume (Equal (i, x))))
           val other = discharge (Not e) (finish (assume (Not e) :: turn :: known) (A (i, cp)) (4, [x, x, i, p]) (4, [x, x, i, p, p]))
         in by [same, other] (both (All (i, p))) end])) end
  (* from (c -> d), if i is free in no formula of l: ((all i c) -> (all i d)). known: i is a variable, and free_in_none *)
  fun all_monotone closed l known i (c, d) th =
    let
      val logic = at_list closed l known
      val (all_c, inside) = (A (i, c), T (A (i, c), d))
      val self = by (values itself_for_itself [term c, i] :: formula known c :: known)
        (And (In (Triple (i, i, term c), ff), In (Quadruple (i, i, term c, term c), su)))
      val one = #follow logic (all_c, c, d) (#rule logic 5 [i, i, term c, term c] (T (all_c, c)) (self :: formula known c :: known)) th
      val general = #rule logic 7 [i, term inside] (A (i, inside)) (one :: formula known inside :: known)
      val free = bound_not_free (formula known all_c :: formula known c :: known) (i, term c)
      val moved = T (A (i, inside), T (all_c, A (i, d)))
    in #mp logic (A (i, inside), T (all_c, A (i, d))) general
         (#rule logic 6 [i, term all_c, term d] moved (free :: formula known all_c :: formula known d :: known)) end

  (* the classes of Stage00 and of the lists, for the variables. All other classes must be put in before *)
  fun for_basic_classes th =
    let
      (* formula_rules and all_rule follow from the clauses of f *)
      val one = List.map assume [In (p, f), In (q, f)] @ sets_of [p, q]
      val two = List.map assume [In (i, w), In (p, f)] @ sets_of [i, p]
      val rules =
        [by [closed_by formulas 0 [], code_set 0 []] (hd formula_rules),
         close ["p", "q"] (given [In (p, f), In (q, f)] (by (closed_by formulas 2 [p, q] :: code_set 2 [p, q] :: one) (In (To (p, q), f)))),
         close ["i", "p"] (given [In (i, w), In (p, f)] (by (closed_by formulas 3 [i, p] :: code_set 4 [i, p] :: two) (In (All (i, p), f))))]
      val th = without rules (given (formula_rules @ [all_rule]) th)
    in List.foldl (fn (m, th) => with_class m th) th (List.map meaning
      [("oc", Occurs (f, ls), occurs_clauses (f, ls)), ("ls", Lists f, list_clauses f),
       ("ff", FreeFor (w, f, nf), free_for_clauses (w, f, nf)), ("nf", NotFreeIn (w, f), not_free_clauses (w, f)),
       ("su", Substitution (w, f), substitution_clauses (w, f)), ("f", QFormulas w, formula_clauses w)]) end
end;
