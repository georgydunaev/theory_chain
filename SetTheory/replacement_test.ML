(* theory_chain/SetTheory/replacement_test.ML: the statements of replacement.ML, and cases in which its definitions must hold or
   must fail. Load after replacement.ML and ../Stage01/kernel_test.ML (check, finish). *)
structure RT = Replacement (structure Before = Stage03 structure S = Stage04 val definitions = []);
structure RN = Natural (structure Before = Stage03 structure S = Stage04 val definitions = []);
val _ =
  let
    open Terms Stage04 RN Names RN.H QuantifierNames SequentNames ReplacementNames
    fun test name th p = check ("replacement: " ^ name) (List.null (assumptions th) andalso statement th = p)
    val [a, b, re, u] = List.map v ["a", "b", "re", "u"]
    val clauses = replaced_clauses (w, f, nf) (ls, oc)
    val hyps = Clauses.hypotheses re clauses
    val relation = I.assumed re clauses
    fun becomes (s, t) = In (Fivefold (l, a, b, s, t), re)

    (* ---- one occurrence is replaced, another is kept: (a -> a) becomes (b -> a) ---- *)
    val given_here = [In (Bottom, f), List.nth (formula_rules, 1), In (l, ls), In (a, f), In (b, f)]
    val one =
      let
        val known = List.map assume given_here @ sets_of [l, a, b]
        fun sets cs = List.concat (List.map (fn (c, d) => set_of (formula known c) :: set_of (formula known d) ::
                        tuple_sets [l, a, b, term c, term d]) cs)
        val (ca, cb) = (V a, V b)
        val known = sets [(ca, ca), (ca, cb), (T (ca, ca), T (cb, ca))] @ known
        val same = by (closed_by relation 0 [l, a, b, a] :: known) (becomes (a, a))
        val here = by (closed_by relation 1 [l, a, b] :: known) (becomes (a, b))
      in by (closed_by relation 2 [l, a, b, a, a, b, a] :: same :: here :: known) (becomes (To (a, a), To (b, a))) end

    (* ---- if (all i p) becomes (all i u), and i may be free in l, then p is u, or the whole formula is replaced ---- *)
    val (s, t) = (All (i, p), All (i, u))
    val sets = List.map Set [l, a, b, i, p, u]
    val whole = And (Equal (a, s), Equal (b, t))
    val goal = Or (Equal (p, u), Or (whole, free_in_none (f, oc, nf) (i, l)))
    val quantified = I.by_cases relation clauses (Fivefold (l, a, b, s, t)) goal (fn n => fn th =>
      let
        val [l', a', b', i', p', q', p'', q''] = List.map v ["l'", "a'", "b'", "i'", "p'", "q'", "p''", "q''"]
        val (codes, (x, y)) = List.nth ([([], (p', p')), ([], (a', b')),
          ([code_set 2 [p', q'], code_set 2 [p'', q'']], (To (p', q'), To (p'', q''))),
          ([code_set 4 [i', p'], code_set 4 [i', p'']], (All (i', p'), All (i', p'')))], n)
        val known = th :: code_set 4 [i, p] :: code_set 4 [i, u] :: codes @ sets_of [l', a', b', i', p', q', p'', q''] @ List.map assume sets
        val (one, two) = ([l, a, b, s, t], [l', a', b', x, y])
        val parts = tuple_parts one two @ tuple_sets one @ tuple_sets two @ known
        val equal = List.map (fn (t, t') => by parts (Equal (t, t'))) (ListPair.zipEq (one, two))
        val [e_l, e_a, e_b, e_s, e_t] = equal
      in case n of
           0 => by (values (#2 (valOf (List.find (fn (n, _) => n = "all") C.equal_parts))) [i, p, i, u] ::
                    Q.transitive e_s (Q.symmetric e_t) :: known) goal
         | 1 => by [Q.transitive e_a (Q.symmetric e_s), Q.transitive e_b (Q.symmetric e_t)] goal
         | 2 => by (codes_law "-> and all" [p', q', i, p] :: Q.symmetric e_s :: known) goal
         | _ =>
             let val same = by (codes_law "all" [i, p, i', p'] :: e_s :: known) (Equal (i, i'))
                 val none = by [th] (free_in_none (f, oc, nf) (i', l'))
             in by [Q.replace [Q.symmetric same, Q.symmetric e_l] none (free_in_none (f, oc, nf) (i, l))] goal end
      end)
  in
    test "equivalent formulas can be replaced in Stage01" RT.replacement
      (every ["w", "s", "l", "a", "b", "k.x", "k.y"]
        (let val here = Stage01Theorems w (v "s")
             fun proves c = In (Ordered (l, c), here)
         in chain (List.map Set [l, a, b, x, y] @ [In (Fivefold (l, a, b, x, y), ReplacedIn w), proves (To (a, b)), proves (To (b, a))])
              (And (proves (To (x, y)), proves (To (y, x)))) end));
    test "Stage02 proves only theorems of Stage01" RT.stage02_to_stage01
      (every ["w", "s", "z"] (Implies (In (v "z", Stage02Theorems w (v "s")), In (v "z", Stage01Theorems w (v "s")))));
    test "one occurrence is replaced, another is kept: (a -> a) becomes (b -> a)" (given (hyps @ given_here) one)
      (chain (hyps @ given_here) (becomes (To (a, a), To (b, a))));
    test "inside (all i p) nothing is replaced, if i is free in an assumption" (given (hyps @ sets) quantified)
      (chain (hyps @ sets) (Implies (becomes (s, t), goal)));
    finish ()
  end;
