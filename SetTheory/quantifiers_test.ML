(* theory_chain/SetTheory/quantifiers_test.ML: the statements of quantifiers.ML, and cases in which its definitions must hold
   or must fail. Load after quantifiers.ML and ../Stage01/kernel_test.ML (check, finish). *)
structure QT = Quantifiers (structure Before = Stage03 structure S = Stage04 val definitions = []);
structure QC = Codes (structure Before = Stage03 structure S = Stage04 val definitions = []);
structure QI = Inductive (structure Before = Stage03 structure S = Stage04 val definitions = []);
structure QX = Relations (structure Before = Stage03 structure S = Stage04 val definitions = []);
structure QTools = Tools (structure Before = Stage03 structure S = Stage04 val definitions = []);
val _ =
  let
    open Terms Names CodeNames QTools QuantifierNames
    fun test name th p = check ("quantifiers: " ^ name) (List.null (Stage04.assumptions th) andalso Stage04.statement th = p)
    val v = Variable
    val (assume, discharge) = (Stage04.assume, Stage04.discharge)
    val [a, f, g, h, i, j, s, t, w, x, nf] = List.map v ["a", "f", "g", "h", "i", "j", "s", "t", "w", "x", "nf"]
    val one_more = Forall ("x", Iff (In (x, t), Or (In (x, s), Equal (x, a))))
    val fewer = Forall ("i", Implies (In (i, h), And (In (i, g), In (Ordered (i, a), NotFree w))))

    (* ---- what follows from equal pairs and equal codes, if all variables are sets ---- *)
    fun set_facts th = List.concat (List.map (fn x => List.map (fn c =>
        let val p = In (v x, c) in discharge p (N.element_is_set (assume p)) end) [w, f]) (variables (Stage04.statement th)))
    val eq = Equal
    (* the law for the pair of Names, for the pair with fixed bound names *)
    fun ordered_is_set (s, t) = Q.replace [] (N.ordered_is_set (s, t)) (chain [Set s, Set t] (Set (Ordered (s, t))))
    fun pair_parts known (s, t) (s', t') set = 
      let val both = And (eq (s, s'), eq (t, t'))
      in by (set :: Q.replace [] (values QX.ordered_equal [s, t, s', t'])
           (chain [Set s, Set t, Set s', Set t', eq (Ordered (s, t), Ordered (s', t'))] both) :: known) both end
    fun parts name ts known = values (#2 (valOf (List.find (fn (n, _) => n = name) (QC.equal_parts @ QC.different)))) ts
    fun turned (s, t) = discharge (eq (s, t)) (Q.symmetric (assume (eq (s, t))))
    fun joined (r, s, t) =                                  (* (r = s) -> ((r = t) -> (s = t)) *)
      given [eq (r, s), eq (r, t)] (Q.transitive (Q.symmetric (assume (eq (r, s)))) (assume (eq (r, t))))
    val code_sets = QC.sets
    val (ij, all_ij) = (Member (i, j), All (j, Member (i, j)))
    val outside = List.map assume [In (i, w), In (j, w)]
    val outer = outside @ List.map N.element_is_set outside
    val ij_set = by (values (List.nth (code_sets, 3)) [i, j] :: outer) (Set ij)
    val all_set = by (values (List.nth (code_sets, 4)) [j, ij] :: ij_set :: outer) (Set all_ij)
    val [i', j', k', p', q'] = List.map v ["i'", "j'", "k'", "p'", "q'"]
    fun sets_of_codes ts = List.map (fn (n, ts) => values (List.nth (code_sets, n)) ts) ts

    (* ---- the variable i is free in (i in j) ---- *)
    val not_free = QI.assumed nf (not_free_clauses (w, f))
    val member_free = QI.by_cases not_free (not_free_clauses (w, f)) (Ordered (i, ij)) False (fn n => fn th =>
      let
        val (code, kinds) = List.nth ([(Bottom, []), (Member (j', k'), [(3, [j', k'])]), (To (p', q'), [(2, [p', q'])]),
                                       (All (i', p'), [(4, [i', p'])]), (All (j', p'), [(4, [j', p'])])], n)
        val known = th :: ij_set :: List.nth (code_sets, 0) :: sets_of_codes kinds @ set_facts th @ outer
        val equal = pair_parts known (i, ij) (i', code) ij_set
        val reason = List.nth ([[parts "_|_ and in" [i, j] [], turned (ij, Bottom)],
          [parts "in" [i, j, j', k'] [], joined (i, j', i')],
          [parts "-> and in" [p', q', i, j] [], turned (ij, code)], [parts "in and all" [i, j, i', p'] []], [parts "in and all" [i, j, j', p'] []]], n)
      in by (equal :: reason @ known) False end)

    (* ---- the variable j is not free for i in (all j (i in j)), if i and j are different ---- *)
    val i_free_in_all =                                     (* then i is free in (all j (i in j)) *)
      QI.by_cases not_free (not_free_clauses (w, f)) (Ordered (i, all_ij)) (Equal (i, j)) (fn n => fn th =>
        let
          val (code, kinds) = List.nth ([(Bottom, []), (Member (j', k'), [(3, [j', k'])]), (To (p', q'), [(2, [p', q'])]),
                                         (All (i', p'), [(4, [i', p'])]), (All (j', p'), [(4, [j', p'])])], n)
          val known = th :: ij_set :: all_set :: List.nth (code_sets, 0) :: sets_of_codes kinds @ set_facts th @ outer
          val equal = pair_parts known (i, all_ij) (i', code) all_set
          val back = turned (all_ij, code)
          fun reason 0 = [parts "_|_ and all" [j, ij] [], back]
            | reason 1 = [parts "in and all" [j', k', j, ij] [], back]
            | reason 2 = [parts "-> and all" [p', q', j, ij] [], back]
            | reason 3 = [parts "all" [j, ij, i', p'] [], turned (i, i'), turned (j, i'), joined (i', i, j)]
            | reason _ =
                let val same = by (parts "all" [j, ij, j', p'] [] :: equal :: known) (And (eq (j, j'), eq (ij, p')))
                    val both = [Q.symmetric (Rules.and_left equal), Q.symmetric (Rules.and_right same)]
                in [Q.replace both (by [th] (In (Ordered (i', p'), nf))) (In (Ordered (i, ij), nf)), member_free] end
        in by (equal :: reason n @ known) (Equal (i, j)) end)
    val capture =
      let
        val ff = v "ff"
        val clauses = free_for_clauses (w, f, nf)
        val free_for = QI.assumed ff clauses
        val (a', b') = (v "a'", v "b'")
        val inner = by (ordered_is_set (i, all_ij) :: all_set :: outer) (Set (Ordered (i, all_ij)))
      in QI.by_cases free_for clauses (Triple (j, i, all_ij)) (Equal (i, j)) (fn n => fn th =>
        let
          val (code, kinds) = List.nth ([(Bottom, []), (Member (a', b'), [(3, [a', b'])]), (To (p', q'), [(2, [p', q'])]),
                                         (All (k', p'), [(4, [k', p'])]), (All (k', p'), [(4, [k', p'])])], n)
          val known = th :: inner :: ij_set :: all_set :: List.nth (code_sets, 0) :: sets_of_codes kinds @ set_facts th @ outer
          val code_set = by known (Set code)
          val first = pair_parts (ordered_is_set (i', code) :: code_set :: known) (j, Ordered (i, all_ij)) (j', Ordered (i', code)) inner
          val equal = pair_parts (first :: code_set :: known) (i, all_ij) (i', code) all_set
          val back = turned (all_ij, code)
          fun reason 0 = [parts "_|_ and all" [j, ij] [], back]
            | reason 1 = [parts "in and all" [a', b', j, ij] [], back]
            | reason 2 = [parts "-> and all" [p', q', j, ij] [], back]
            | reason 3 = [Q.replace [Q.symmetric (Rules.and_left equal), Q.symmetric (Rules.and_right equal)]
                            (by [th] (In (Ordered (i', code), nf))) (In (Ordered (i, all_ij), nf)), i_free_in_all]
            | reason _ = [parts "all" [j, ij, k', p'] [], joined (j, k', j')]
        in by (first :: equal :: reason n @ known) (Equal (i, j)) end) end

    (* ---- the classes for the variables f, nf, ff ---- *)
    val c = QFormulas w
    fun facts class clauses = QI.defined class clauses
    fun without [] th = th
      | without (h :: hs) th = (case Stage04.statement th of Implies (p, _) => without hs (use (Q.replace [] h p) th) | _ => raise Fail "without")
    val nf_facts = List.map (fn th => values (close ["f"] th) [c]) (facts (NotFreeIn (w, f)) (not_free_clauses (w, f)))
    val ff_class = FreeFor (w, f, nf)
    val ff_facts = List.map (fn th => values (close ["f", "nf"] th) [c, NotFree w]) (facts ff_class (free_for_clauses (w, f, nf)))
    val nf_hyps = Clauses.hypotheses nf (not_free_clauses (w, f))
    val ff_hyps = Clauses.hypotheses (v "ff") (free_for_clauses (w, f, nf))
    val variables_of_w = [In (i, w), In (j, w)]
    val member_free = without nf_facts (values (close ["f", "nf"] (given (nf_hyps @ variables_of_w) member_free)) [c, NotFree w])
    val capture = without (nf_facts @ ff_facts)
      (values (close ["f", "nf", "ff"] (given (nf_hyps @ ff_hyps @ variables_of_w) capture)) [c, NotFree w, FreeFor (w, c, NotFree w)])

    (* ---- a case that must hold: ((all i (i in j)) -> (j in j)) is provable in Stage00, for different i and j ---- *)
    val different = Not (Equal (i, j))
    val (jj, theorems) = (Member (j, j), Theorems w (s, w))
    val example =
      let
        val known = assume different :: outer
        val nots = [discharge (Equal (j, i)) (Q.symmetric (assume (Equal (j, i)))), Q.reflexive i, Q.reflexive j]
        val formula_facts = facts c (formula_clauses w)
        fun member (s, t) = by (values (List.nth (formula_facts, 1)) [s, t] :: values (List.nth (code_sets, 3)) [s, t] :: known) (In (Member (s, t), c))
        val formulas = [member (i, j), member (j, j)]
        val sets = List.map N.element_is_set formulas
        fun pair_set (s, t) known = by (ordered_is_set (s, t) :: known) (Set (Ordered (s, t)))
        val one = pair_set (i, ij) (sets @ known)
        val both = pair_set (ij, jj) (sets @ known)
        val two = pair_set (i, Ordered (ij, jj)) (both :: known)
        val free = by (values (List.nth (ff_facts, 1)) [j, i, i, j] :: pair_set (j, Ordered (i, ij)) (one :: known) :: known) (In (Triple (j, i, ij), FreeFor (w, c, NotFree w)))
        val su_facts = List.map (fn th => values (close ["f"] th) [c]) (facts (Substitution (w, f)) (substitution_clauses (w, f)))
        val put = by (values (List.nth (su_facts, 1)) [j, i, i, j, j, j] :: pair_set (j, Triple (i, ij, jj)) (two :: known) :: nots @ known)
          (In (Quadruple (j, i, ij, jj), Substitution (w, c)))
        val names = ["f", "nf", "ff", "su"]
        val base = (w, f, nf, v "ff", v "su")
        val rule = List.nth (facts (Proofs base (s, g)) (proof_clauses base (s, g)), 5)
        val rule = values (close (names @ ["g"]) rule) [c, NotFree w, FreeFor (w, c, NotFree w), Substitution (w, c), w, i, j, ij, jj]
        val left = by (values (List.nth (code_sets, 4)) [i, ij] :: sets @ known) (Set (All (i, ij)))
        val result = by (values (List.nth (code_sets, 2)) [All (i, ij), jj] :: left :: sets) (Set (To (All (i, ij), jj)))
      in given (variables_of_w @ [different]) (by (rule :: free :: put :: result :: formulas @ known) (In (To (All (i, ij), jj), theorems))) end
  in
    test "only formulas are provable" QT.only_formulas (every ["w", "s", "g", "x"] (Implies (In (x, Theorems w (s, g)), In (x, QFormulas w))));
    test "the deduction theorem" QT.deduction (every ["w", "s", "t", "g", "h", "a"] (chain [In (a, QFormulas w), one_more, fewer]
      (Forall ("x", Implies (In (x, Theorems w (t, h)), In (To (a, x), Theorems w (s, g)))))));
    test "i is free in (i in j)" member_free (chain variables_of_w (Not (In (Ordered (i, ij), NotFree w))));
    test "j is not free for i in (all j (i in j)), if i is not j" capture
      (chain variables_of_w (Implies (In (Triple (j, i, all_ij), FreeFor (w, QFormulas w, NotFree w)), Equal (i, j))));
    test "((all i (i in j)) -> (j in j)) is provable in Stage00" example (chain (variables_of_w @ [different]) (In (To (All (i, ij), jj), theorems)))
  end;
val _ = finish ();
