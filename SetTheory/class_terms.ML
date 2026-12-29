(* theory_chain/SetTheory/class_terms.ML: the theorem that justifies Stage04, proved in Stage04 for coded formulas: what Stage04
   proves about formulas without class terms is a theorem of Stage03. Load after translation.ML. Untrusted: each step is made by S.

   It is the theorem of ../Stage00/workshop/class_terms, proved without BASE. ../Stage04/THEOREM.md has the proof on paper. *)
structure ListNames =
struct
  local
    open Terms Names CodeNames QuantifierNames ExpressionNames
    val v = Variable
    val (p, l, r, m) = (v "p", v "l", v "r", v "m")
    val fo = ExpressionNames.F
  in
    (* (l, m): the list m has the translations of the formulas in the list l *)
    fun translated_list_clauses tx : Clauses.clause list =
      [{variables = [], side = Not False, premises = [], result = Ordered (Nil, Nil)},
       {variables = ["p", "l", "r", "m"], side = And (Set p, And (Set l, And (Set r, And (Set m, In (Ordered (fo, Ordered (v "n1", Ordered (p, r))), tx))))),
        premises = [Ordered (l, m)], result = Ordered (Cons (p, l), Cons (r, m))}]
  end
end;

functor ClassTerms (structure Before : STAGE03 structure S : STAGE04 where type stage03 = Before.theorem
                    val definitions : Kernel.theorem list) =
struct
  structure Tr = Translation (structure Before = Before structure S = S val definitions = definitions)
  structure E4 = Tr.E4
  structure Laws = Tr.Laws
  open Names CodeNames QuantifierNames SequentNames ReplacementNames LeibnizNames ExpressionNames ShapeNames TranslationNames ListNames
  open Terms S Laws.M.H.Tools.Rules Laws.M Laws.M.H Laws Tr.A.C Tr.A Tr
  val (old, f4, ls4, oc4, tl) = (v "old", v "f4", v "ls4", v "oc4", v "tl")
  val old_formulas = I.assumed old (formula_clauses u4)
  val lists4 = I.assumed ls4 (list_clauses f4)
  val occurs4 = I.assumed oc4 (occurs_clauses (f4, ls4))
  val translated_list = I.assumed tl (translated_list_clauses (v "tx"))
  (* f4 is the class of the formulas of Stage04 *)
  val f4_law = assume (Forall ("k.x", Implies (Set (v "k.x"), Iff (In (v "k.x", f4), is_a fo (v "k.x")))))

  (* ---- the translation of a formula that is written out. leaves: the translations of its parts V t, from what is known ---- *)
  fun tx_law xs premises result =                          (* premises: pairs (x, y); result: the clause, its values, x and y *)
    let val (number, ts, more, x, y) = result
        val hyps = List.map (Set o v) xs @ more @ List.map (fn (x, y) => tx (fo, n1, x, y)) premises
    in close xs (given hyps (clause_of number ts (fo, n1, x, y) (List.map assume hyps @ name_sets))) end
  val tx_bottom = tx_law [] [] (0, [], [], Bottom, Bottom)
  val tx_to = tx_law ["p", "q", "r", "s"] [(p, r), (q, s)] (2, [p, q, r, s], [], To (p, q), To (r, s))
  val tx_all = tx_law ["i", "p", "r"] [(p, r)] (3, [i, p, r], [In (i, u4)], All (i, p), All (i, r))
  fun translated known leaves c =
    case c of
      V t => leaves t
    | B => (B, tx_bottom)
    | T (c, d) =>
        let val ((c', one), (d', two)) = (translated known leaves c, translated known leaves d)
            val ts = List.map term [c, d, c', d']
        in (T (c', d'), by (values tx_to ts :: one :: two :: List.map (E4.code_is_set known) ts @ known) (tx (fo, n1, To (term c, term d), To (term c', term d')))) end
    | A (i, c) =>
        let val (c', one) = translated known leaves c
            val ts = [i, term c, term c']
        in (A (i, c'), by (values tx_all ts :: one :: List.map (E4.code_is_set known) ts @ known) (tx (fo, n1, All (i, term c), All (i, term c')))) end

  (* from two translations y and y2 of the formula x: they are equal *)
  fun unique known (k, n, x) (y, y2) =
    let val sets = List.map (E4.code_is_set known) [k, n, x, y]
        val th = from_tuple unique_body [k, n, x, y] (use (by known (tx (k, n, x, y))) (values unique_v [tuple [k, n, x, y]]) :: sets @ known)
    in by (values th [y2] :: E4.code_is_set known y2 :: known) (Equal (y, y2)) end

  (* ---- a formula without class terms is equivalent to its translation ---- *)
  fun old_is x = And (is_a fo x, And (In (x, f), Exists ("k.y", And (Set ky, And (tx (fo, n1, x, ky), two_ways Nil (ky, x))))))
  val old_v =
    let
      fun inner known name x proof =
        let val h = by known (old_is x)
        in take name (and_right (and_right h)) (fn e => proof (v name, learn (fo, n1, x, v name) (h :: e :: known))) end
      fun result known (x, y) more formula_x expression =
        by (expression :: formula_x :: witness (y, "k.y", And (Set ky, And (tx (fo, n1, x, ky), two_ways Nil (ky, x)))) (by (more @ known) (And (Set y, And (tx (fo, n1, x, y), two_ways Nil (y, x))))) :: known) (old_is x)
      fun ex_clause known number ts x = E4.clause_of E4.expressions number ts [fo, x] known
      (* a formula c that is written out, with its translation c' *)
      fun written known leaves (number, ts) c =
        let val (c', th) = translated known leaves c
            val same = same_shape (List.map (fn n => values free_in_nil [n]) [i] @ known) Nil (c', c)
        in result known (term c, term c') [th, same, E4.code_is_set known (term c')] (formula known c) (ex_clause known number ts (term c)) end
      fun find known t y = (V y, by known (tx (fo, n1, t, y)))
      val start = fn known => List.map (set_from old) [p, q] @ List.map (set_from u4) [i, j] @ name_sets @ known
      val property = ("z", old_is (v "z"))
    in #induction old_formulas property (ListPair.mapEq (fn (goal, step) => prove goal (step o start)) (#goals old_formulas property,
      [fn known => written known (fn _ => raise Fail "no leaf") (0, []) B,
       fn known =>
         let
           val known = users [i, j] known
           val term4 = fn i => E4.clause_of E4.expressions 4 [i] [te, i] known
           val (x, y) = (Member (i, j), At (Eq (n1, i), Eq (n2, j)))
           val known = List.map (fn (n, i) => values eq_formula [n, i]) [(n1, i), (n2, j)] @ sets_of [Eq (n1, i), Eq (n2, j), y] @
             values at_formula [Eq (n1, i), Eq (n2, j)] :: new_facts @ known
           fun variable (n, i) = clause_of 4 [n, i] (te, n, i, Eq (n, i)) known
           val th = clause_of 1 [i, j, Eq (n1, i), Eq (n2, j)] (fo, n1, x, y) (variable (n1, i) :: variable (n2, j) :: known)
         in result known (x, y) [th, values old_atom [i, j]] (member_in known (i, j)) (E4.clause_of E4.expressions 1 [i, j] [fo, x] (term4 i :: term4 j :: known)) end,
       fn known => inner known "k.y1" p (fn (y, known) => inner known "k.y2" q (fn (z, known) =>
         written known (fn t => find known t (if t = p then y else z)) (2, [p, q]) (T (V p, V q)))),
       fn known => inner (users [i] known) "k.y1" p (fn (y, known) => written known (fn t => find known t y) (3, [i, p]) (A (i, V p)))])) end

  (* a formula or a term x that is known has a translation; proof gets a name for it *)
  fun with_translation known name x proof =
    let val all = use (by known (is_a fo x)) (values exists_v [Ordered (fo, x)])
        val some = by (from_tuple exists_body [fo, x] (all :: E4.code_is_set known fo :: E4.code_is_set known x :: known) :: kind_facts) (some_y (fo, n1, x))
    in take name some (fn h => proof (v name, learn (fo, n1, x, v name) (h :: known))) end

  (* ---- ((all i p) -> q), where q is p with the term a for i: its translation is provable ---- *)
  val instantiated =
    let
      val sets = List.map Set [a, i, p, q, y, z]
      val given_put = In (tuple [a, i, fo, p, q], sx)
      val hyps = sets @ [given_put, tx (fo, n1, p, y), tx (fo, n1, q, z)]
      val known = List.map assume hyps @ name_sets
      val parts = from_tuple (fn [s, i, k, x, y] => And (is_a k x, And (is_a k y, And (is_a te s, In (i, u4)))) | _ => raise Fail "put") [a, i, fo, p, q]
        (use (assume given_put) (values E4.put_is_expression [tuple [a, i, fo, p, q]]) :: E4.code_is_set known fo :: known)
      val known = users [i] (parts :: known)
      val known = learn (fo, n1, p, y) (learn (fo, n1, q, z) known)
      val known = learn_new (fo, n1, p, y) (learn_new (fo, n1, q, z) known)
      val some = use (by known (is_a te a)) (values described_v [Ordered (te, a)])
      val some = by (from_tuple term_body [te, a] (some :: E4.code_is_set known te :: known) :: kind_facts) (Exists ("k.e", described (a, ke)))
      val goal = proves Nil (To (All (i, y), z))
      val th = take "k.e1" some (fn h =>
        let
          val e = v "k.e1"
          val known = learn (te, n3, a, e) (h :: E4.code_is_set known te :: known)
          val at_e = values (from_tuple put_body [a, i, fo, p, q]
            (use (assume given_put) (values translated_put_v [tuple [a, i, fo, p, q]]) :: E4.code_is_set known fo :: known)) [e]
          val three = by (at_e :: h :: kind_facts) (goal_for (fo, n1, p, q, i, e))
        in take_three "1" three (fn (y', z', w) => fn h =>
             let
               val known = h :: known
               val same = [unique known (fo, n1, p) (y, y'), unique known (fo, n1, q) (z, z')]
               val h = Q.replace same (by known (And (put (n3, i) (y', w), two_ways (Cons (e, Nil)) (w, z')))) (And (put (n3, i) (y, w), two_ways (Cons (e, Nil)) (w, z)))
             in by (values put_term [n3, i, e, y, w, z] :: h :: kind_facts @ known) goal end) end)
    in close ["a", "i", "p", "q", "y", "z"] (given hyps th) end

  (* ---- the law of class terms ---- *)
  (* a name for a large term t: proof gets a variable that is equal to t. The theorem that it proves does not have this variable *)
  fun with_name name t proof =
    let val h = Equal (v name, t)
    in use (Q.reflexive t) (all_elim t (generalisation name (discharge h (proof (v name, assume h))))) end
  fun provable_y x = Exists ("k.y", And (Set ky, And (tx (fo, n1, x, ky), proves Nil ky)))
  (* first for variables in place of its atoms p, q, r and their translations y, z, s, since these codes are large. c: "i is a set" *)
  val class_shape =
    let
      val pairs = [(p, y), (q, z), (r, s)]
      fun it (p, q, r) = both (V q, conj (exists (k, V r), V p))
      val hyps = List.map Set [k, p, q, r, y, z, s] @ [In (k, u4)] @ List.map (fn (x, y) => tx (fo, n1, x, y)) pairs @
        [In (c, f), two_ways Nil (z, Conj (c, y)), two_ways Nil (c, Some (k, s))]
      val known = List.foldl (fn ((x, y), known) => learn (fo, n1, x, y) known) (users [k] (List.map assume hyps @ name_sets)) pairs
      fun leaf t = let val y = #2 (valOf (List.find (fn (x, _) => x = t) pairs)) in (V y, by known (tx (fo, n1, t, y))) end
      val (x', th) = translated known leaf (it (p, q, r))
      val th = by (th :: E4.code_is_set known (term x') :: values class_law [k, z, c, s, y] :: known)
        (And (Set (term x'), And (tx (fo, n1, term (it (p, q, r)), term x'), proves Nil (term x'))))
    in close ["k", "p", "q", "r", "y", "z", "s", "c"] (given hyps
         (witness (term x', "k.y", And (Set ky, And (tx (fo, n1, term (it (p, q, r)), ky), proves Nil ky))) th)) end
  val into_second =
    let val h = Equal (y, z)
    in close ["k.x", "y", "z"] (discharge h (discharge (provable_y (Both (x, z)))
         (Q.replace [assume h] (assume (provable_y (Both (x, z)))) (provable_y (Both (x, y)))))) end
  val class_translated =
    let
      val hyps = List.map Set [i, k, p, y, a, b, c] @ [In (i, u4), In (k, u4), differ (k, i), tx (fo, n1, p, y)] @ class_law_parts (k, i, p) (a, b, c)
      val known = users [i, k] (List.map assume hyps @ name_sets)
      val known = implied (Equal (i, k)) Q.symmetric :: learn_new (fo, n1, p, y) (learn (fo, n1, p, y) known)
      val [a_is, b_is, c_is] = List.map assume (class_law_parts (k, i, p) (a, b, c))
      val (class, d) = (Abstract (i, p), Is (n2, i, y))
      val (atom, old_atom') = (At (Eq (n1, i), d), old_atom_of (i, k))
      val known = List.map (fn (n, i) => values eq_formula [n, i]) [(n1, i), (n2, k)] @ values class_formula [n2, i, y] ::
        kind_facts @ sets_of [Eq (n1, i), Eq (n2, k), d, old_atom', atom] @
        values at_formula [Eq (n1, i), Eq (n2, k)] :: values at_formula [Eq (n1, i), d] :: values set_formula [i, n0] :: new_facts @ known
      fun variable (n, i) = clause_of 4 [n, i] (te, n, i, Eq (n, i)) known
      val class_in = clause_of 5 [n2, i, p, y] (te, n2, class, d) known
      val one = clause_of 1 [i, k, Eq (n1, i), Eq (n2, k)] (fo, n1, Member (i, k), old_atom') (variable (n1, i) :: variable (n2, k) :: known)
      val two = clause_of 1 [i, class, Eq (n1, i), d] (fo, n1, Member (i, class), atom) (variable (n1, i) :: class_in :: known)
      val goal = provable_y (Both (a, c))
    in close ["i", "k", "p", "y", "a", "b", "c"] (given hyps
         (with_name "k.a1" atom (fn (a', a'_is) => with_name "k.a2" old_atom' (fn (b', b'_is) => with_name "k.a3" (IsS (n0, i)) (fn (e, e_is) => with_name "k.a4" (Member (i, k)) (fn (m, m_is) =>
           let
             val ts = [k, p, a, m, y, a', b', e]
             val body = Conj (IsS (n0, i), y)
             val premises =
               [Q.replace [a_is, a'_is] two (tx (fo, n1, a, a')), Q.replace [b'_is, m_is] one (tx (fo, n1, m, b')),
                into_ways Nil (a'_is, Q.equal [e_is] (Conj (e, y), body)) (by (values class_atom [i, y] :: known) (two_ways Nil (atom, body))),
                into_ways Nil (e_is, Q.equal [b'_is] (Some (k, b'), Some (k, old_atom'))) (by (values set_translated [i, k] :: known) (two_ways Nil (IsS (n0, i), Some (k, old_atom')))),
                Q.replace [e_is] (by (values set_formula [i, n0] :: known) (In (IsS (n0, i), f))) (In (e, f)),
                Q.replace [a'_is] (E4.code_is_set known atom) (Set a'), Q.replace [b'_is] (E4.code_is_set known old_atom') (Set b')]
             val th = by (values class_shape ts :: Q.replace [m_is] (E4.code_is_set known (Member (i, k))) (Set m) :: premises @ known) (provable_y (Both (a, Conj (Some (k, m), p))))
           in by [values into_second [a, c, Conj (Some (k, m), p)], th, Q.transitive c_is (Q.equal [Q.transitive b_is (Q.symmetric (Q.equal [m_is] (Some (k, m), IsSet k i)))] (Conj (b, p), Conj (Some (k, m), p)))] goal end)))))) end
end;
