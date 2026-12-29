(* theory_chain/SetTheory/sequents_test.ML: the statements of sequents.ML, and cases in which its definitions must hold or must
   fail. Load after sequents.ML and ../Stage01/kernel_test.ML (check, finish). *)
structure SQ = SequentTheorems (structure Before = Stage03 structure S = Stage04 val definitions = []);
structure SC = Codes (structure Before = Stage03 structure S = Stage04 val definitions = []);
structure SI = Inductive (structure Before = Stage03 structure S = Stage04 val definitions = []);
structure SX = Relations (structure Before = Stage03 structure S = Stage04 val definitions = []);
structure SH = Hilbert (structure Before = Stage03 structure S = Stage04 val definitions = []);
val _ =
  let
    open Terms Stage04 Names SH QuantifierNames SequentNames
    fun test name th p = check ("sequents: " ^ name) (List.null (assumptions th) andalso statement th = p)
    val [l, s, x, y, u, ls, oc, sq, nf, ff, su] = List.map v ["l", "s", "k.x", "k.y", "k.u", "ls", "oc", "sq", "nf", "ff", "su"]
    val (c, logic0, logic1) = (QFormulas w, Theorems w (s, w), Stage01Theorems w s)
    val translated = In (Triple (l, x, y), Translated w)

    (* ---- the definitions of lists and of "occurs in", for a class f of formulas ---- *)
    fun code_set n ts = values (List.nth (SC.sets, n)) ts
    fun set_from t c = discharge (In (t, c)) (N.element_is_set (assume (In (t, c))))
    fun pair_set (s, t) = is (chain [Set s, Set t] (Set (Ordered (s, t)))) (N.ordered_is_set (s, t))
    fun pair_parts (s, t) (s', t') =
      is (chain [Set s, Set t, Set s', Set t', Equal (Ordered (s, t), Ordered (s', t'))] (And (Equal (s, s'), Equal (t, t'))))
        (values SX.ordered_equal [s, t, s', t'])
    fun differ name ts = values (#2 (valOf (List.find (fn (n, _) => n = name) SC.different))) ts
    val occurs = SI.assumed oc (occurs_clauses (f, ls))
    val (p', q', l') = (v "p'", v "q'", v "l'")
    val nothing_in_nil =
      let
        val pair = Ordered (p, Nil)
        val h = In (pair, oc)
        val th = SI.by_cases occurs (occurs_clauses (f, ls)) pair False (fn n => fn th =>
          let val t = if n = 0 then Cons (p', l') else Cons (q', l')
              val part = if n = 0 then p' else q'
          in by [th, assume (Set p), code_set 5 [], code_set 6 [part, l'], pair_parts (p, Nil) (p', t), differ "nil and cons" [part, l'],
                 set_from p' f, set_from q' f, set_from l' ls] False end)
      in given (Clauses.hypotheses oc (occurs_clauses (f, ls)) @ [Set p, h]) (use (assume h) th) end

    (* ---- (p -> p) is provable from the empty list, for the assumption p that is then discharged ---- *)
    val clauses = sequent_clauses (w, f, nf, ff, su) (ls, oc, s)
    val example =
      let
        val lists = List.map assume (Clauses.hypotheses ls (list_clauses f))
        val occurring = List.map assume (Clauses.hypotheses oc (occurs_clauses (f, ls)))
        val rules = List.map assume (Clauses.hypotheses sq clauses)
        val one = Cons (p, Nil)
        val p_in = assume (In (p, f))
        val known = [p_in, N.element_is_set p_in, code_set 5 []]
        val known = by (code_set 6 [p, Nil] :: known) (Set one) :: known
        val known = by (List.nth (lists, 0) :: known) (In (Nil, ls)) :: known
        val known = by (values (List.nth (lists, 1)) [p, Nil] :: known) (In (one, ls)) :: known
        val known = by (values (List.nth (occurring, 0)) [p, Nil] :: pair_set (p, one) :: known) (In (Ordered (p, one), oc)) :: known
        val known = by (values (List.nth (rules, 6)) [one, p] :: pair_set (one, p) :: known) (In (Ordered (one, p), sq)) :: known
        val pp = formula [p_in] (T (V p, V p))
        val th = by (values (List.nth (rules, 9)) [Nil, p, p] :: pair_set (Nil, To (p, p)) :: N.element_is_set pp :: known)
                   (In (Ordered (Nil, To (p, p)), sq))
      in given (formula_rules @ Clauses.hypotheses ls (list_clauses f) @ Clauses.hypotheses oc (occurs_clauses (f, ls)) @
                Clauses.hypotheses sq clauses @ [In (p, f)]) th end
  in
    test "each list and formula have a translation" SQ.implication_exists
      (every ["w", "l"] (Implies (In (l, Lists c), Forall ("k.x", Implies (In (x, c), Exists ("k.y", And (In (y, c), translated)))))));
    test "what is provable in Stage01 has a translation that is provable in Stage00" SQ.stage01_to_stage00
      (every ["w", "s", "l", "k.x"] (chain [Set l, Set x, In (Ordered (l, x), logic1)]
        (And (In (l, Lists c), And (In (x, c), Forall ("k.y", chain [In (y, c), translated] (In (y, logic0))))))));
    test "without assumptions, Stage01 proves only theorems of Stage00" SQ.nothing_new
      (every ["w", "s", "k.x"] (chain [Set x, In (Ordered (Nil, x), logic1)] (In (x, logic0))));
    test "no formula occurs in the empty list" nothing_in_nil
      (chain (Clauses.hypotheses oc (occurs_clauses (f, ls)) @ [Set p]) (Not (In (Ordered (p, Nil), oc))));
    test "(p -> p) is provable from the empty list, by the assumption p and its discharge" example
      (chain (formula_rules @ Clauses.hypotheses ls (list_clauses f) @ Clauses.hypotheses oc (occurs_clauses (f, ls)) @
        Clauses.hypotheses sq clauses @ [In (p, f)]) (In (Ordered (Nil, To (p, p)), sq)));
    finish ()
  end;
