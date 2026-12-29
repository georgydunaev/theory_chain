(* theory_chain/SetTheory/leibniz_test.ML: the statements of leibniz.ML, and cases in which its definitions must hold or must
   fail. Load after leibniz.ML and ../Stage01/kernel_test.ML (check, finish). *)
structure LT = Leibniz (structure Before = Stage03 structure S = Stage04 val definitions = []);
structure LN = Natural (structure Before = Stage03 structure S = Stage04 val definitions = []);
val _ =
  let
    open Terms Stage04 LN Names LN.H QuantifierNames SequentNames ReplacementNames LeibnizNames
    fun test name th p = check ("Leibniz: " ^ name) (List.null (assumptions th) andalso statement th = p)
    val [c, k, le, u, z, p', q'] = List.map v ["c", "k", "le", "u", "z", "p'", "q'"]
    val s = v "s"
    fun differ (s, t) = Not (Equal (s, t))
    val clauses = exchanged_clauses (w, f)
    val hyps = Clauses.hypotheses le clauses
    val exchanged = I.assumed le clauses
    fun becomes (s, t) = In (Quadruple (i, j, s, t), le)

    (* ---- one occurrence is replaced, another is kept: ((i in c) -> (i in c)) becomes ((j in c) -> (i in c)) ---- *)
    val given_here = [List.nth (formula_rules, 1), In (Member (i, c), f), In (Member (j, c), f), In (i, w), In (j, w), In (c, w)]
    val one =
      let
        val known = List.map assume given_here
        val (one, other) = (Member (i, c), Member (j, c))
        val known = set_of (by known (In (one, f))) :: set_of (by known (In (other, f))) :: sets_of [i, j] @ known
        val (d, e) = (T (V one, V one), T (V other, V one))
        val known = set_of (formula known d) :: set_of (formula known e) :: known
        val known = List.concat (List.map (fn (s, t) => tuple_sets [i, j, s, t]) [(one, one), (one, other), (term d, term e)]) @ known
        val same = by (closed_by exchanged 0 [i, j, one] :: known) (becomes (one, one))
        val left = by (closed_by exchanged 1 [i, j, c] :: known) (becomes (one, other))
      in by (closed_by exchanged 4 [i, j, one, one, other, one] :: same :: left :: known) (becomes (term d, term e)) end

    (* ---- if (all j p) becomes (all j u), then p is u ---- *)
    val (s1, s2) = (All (j, p), All (j, u))
    val sets = List.map Set [i, j, p, u]
    val goal = Equal (p, u)
    val captured = I.by_cases exchanged clauses (Quadruple (i, j, s1, s2)) goal (fn n => fn th =>
      let
        val [i', j', c', p1, q1, p2, q2] = List.map v ["i'", "j'", "c'", "p'", "q'", "p''", "q''"]
        fun members (a, b) = ([code_set 3 [#1 a, #2 a], code_set 3 [#1 b, #2 b]], (Member a, Member b))
        val (codes, (x, y)) = List.nth ([([], (p1, p1)), members ((i', c'), (j', c')), members ((c', i'), (c', j')), members ((i', i'), (j', j')),
          ([code_set 2 [p1, q1], code_set 2 [p2, q2]], (To (p1, q1), To (p2, q2))),
          ([code_set 4 [c', p1], code_set 4 [c', p2]], (All (c', p1), All (c', p2)))], n)
        val known = th :: code_set 4 [j, p] :: code_set 4 [j, u] :: codes @ sets_of [i', j', c', p1, q1, p2, q2] @ List.map assume sets
        val (one, two) = ([i, j, s1, s2], [i', j', x, y])
        val parts = tuple_parts one two @ tuple_sets one @ tuple_sets two @ known
        val equal = List.map (fn (t, t') => by parts (Equal (t, t'))) (ListPair.zipEq (one, two))
        val [e_i, e_j, e_1, e_2] = equal
        fun member (s, t) = by (codes_law "in and all" [s, t, j, p] :: Q.symmetric e_1 :: known) goal
      in case n of
           0 => by (codes_law "all" [j, p, j, u] :: Q.transitive e_1 (Q.symmetric e_2) :: known) goal
         | 1 => member (i', c') | 2 => member (c', i') | 3 => member (i', i')
         | 4 => by (codes_law "-> and all" [p1, q1, j, p] :: Q.symmetric e_1 :: known) goal
         | _ =>
             let val same = by (codes_law "all" [j, p, c', p1] :: e_1 :: known) (Equal (j, c'))
             in by [Q.transitive (Q.symmetric same) e_j, th] goal end
      end)
    val equal_statement =
      let val sq = Stage01Theorems w s
      in every ["w", "s"] (Implies (extensional (w, sq), every ["i", "j", "p", "p'", "k", "l"]
           (chain [In (Quadruple (i, j, p, p'), Exchanged (w, QFormulas w)), In (k, w), In (i, w), In (j, w), differ (k, i), differ (k, j),
                   In (p, QFormulas w), In (p', QFormulas w), In (l, Lists (QFormulas w))]
             (In (Ordered (l, To (Same k (i, j), To (p, p'))), sq))))) end
  in
    test "equal variables can be exchanged in Stage01, if extensionality is provable" LT.equal_variables equal_statement;
    test "Stage03 proves only theorems of Stage02, if extensionality is provable" LT.stage03_to_stage02
      (every ["w", "s"] (Implies (extensional (w, Stage01Theorems w s), Forall ("z", Implies (In (z, Stage03Theorems w s), In (z, Stage02Theorems w s))))));
    test "one occurrence is replaced, another is kept" (given (hyps @ given_here) one)
      (chain (hyps @ given_here) (becomes (To (Member (i, c), Member (i, c)), To (Member (j, c), Member (i, c)))));
    test "inside (all j p) nothing is replaced by j" (given (hyps @ sets) captured) (chain (hyps @ sets) (Implies (becomes (s1, s2), goal)));
    finish ()
  end;
