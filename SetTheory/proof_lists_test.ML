(* theory_chain/SetTheory/proof_lists_test.ML: the statement of proof_lists.ML for the four stages, and two small lists. Load after
   proof_lists.ML, expressions.ML and ../Stage01/kernel_test.ML (check, finish). *)
structure LT = ProofLists (structure Before = Stage03 structure S = Stage04 val definitions = []);
val _ =
  let
    open Terms Stage04 LT LT.M Names LT.M.H CodeNames QuantifierNames SequentNames ReplacementNames LeibnizNames ExpressionNames ProofNames
    fun test name th p = check ("proof lists: " ^ name) (List.null (assumptions th) andalso statement th = p)
    val v = Variable
    (* the theorems of a stage are the least class for its clauses. x is in it iff x is a set and occurs in a proof *)
    fun law (c, clauses) = Forall ("pf.x", Iff (In (v "pf.x", c), And (Set (v "pf.x"), Exists ("pf.n",
      And (In (v "pf.n", ProofLists clauses), In (Ordered (v "pf.x", v "pf.n"), Listed))))))
    val oc = LT.oc
    val base = List.map v ["w", "f", "nf", "ff", "su"]
    val [w, f, nf, ff, su, ls, oc', s, re, le] = base @ List.map v ["ls", "oc", "s", "re", "le"]
    val five = (w, f, nf, ff, su)
    val old = List.map v ["u", "f4", "nx", "sx", "old", "ls4", "oc4", "th3"]
    val [u, f4, nx, sx, q, ls4, oc4, th3] = old
    fun stage n (c, clauses) = (* c has other names for bound variables than Clauses.Least *)
      let val p = law (c, clauses)
      in test ("what Stage0" ^ n ^ " proves is what occurs in its proofs") (Q.replace [] (has_proof clauses) p) p end
    val _ = stage "1" (Sequents five (ls, oc', s), sequent_clauses five (ls, oc', s))
    val _ = stage "2" (Stage02Proofs five (ls, oc', re, s), stage02_clauses five (ls, oc', re, s))
    val _ = stage "3" (Stage03Proofs five (ls, oc', re, le, s), stage03_clauses five (ls, oc', re, le, s))
    val four = (u, f4, nx, sx, q, ls4, oc4, th3)
    val _ = stage "4" (Stage04Proofs four, stage04_clauses four)

    (* ---- the rules for formulas as a small logic: _|_ is given, and (p -> q) follows from p and q ---- *)
    val rules = CodeNames.formula_clauses (v "w")
    val d = v "pf.d"
    val clauses = proof_list_clauses oc rules
    val proofs = I.assumed d clauses
    val hyps = Clauses.hypotheses oc listed_clauses @ Clauses.hypotheses d clauses
    val both = To (Bottom, Bottom)
    val sets = [code_set 0 [], code_set 2 [Bottom, Bottom], code_set 5 [], code_set 6 [Bottom, Nil], code_set 6 [both, Nil],
      code_set 6 [both, Cons (Bottom, Nil)]]
    val nil_in = by (closed_by proofs 0 [] :: sets) (In (Nil, d))
    val one = by (closed_by proofs 1 [Nil] :: nil_in :: sets) (In (Cons (Bottom, Nil), d))
    val two = by (closed_by proofs 3 [Bottom, Bottom, Cons (Bottom, Nil)] :: first_in sets (Bottom, Nil) :: one :: sets)
      (In (Cons (both, Cons (Bottom, Nil)), d))
    (* the list with (_|_ -> _|_) alone *)
    val alone = Cons (both, Nil)
    val refused = I.by_cases proofs clauses alone False (fn n => fn h =>
      let
        val (i, p, q, l) = (v "i'", v "p'", v "q'", v "pf.l'")
        val result = List.nth ([Bottom, Bottom, Letter i, To (p, q)], n)
        val known = h :: set_from w i :: set_from d l :: code_set 1 [i] :: code_set 2 [p, q] :: code_set 6 [result, l] :: sets
      in if n = 0 then by (Q.symmetric (by known (Equal (alone, Nil))) :: codes_law "nil and cons" [both, Nil] :: known) False
         else
           let
             val parts = by (codes_law "cons" [both, Nil, result, l] :: known) (And (Equal (both, result), Equal (Nil, l)))
             fun other name ts = by (Q.symmetric (and_left parts) :: codes_law name ts :: known) False
           in case n of
                1 => other "_|_ and ->" [Bottom, Bottom]
              | 2 => other "letter and ->" [i, Bottom, Bottom]
              | _ => by (Q.replace [and_right parts] (by known (occurs (p, l))) (occurs (p, Nil)) :: values not_in_nil [p] :: known) False
           end end)
  in
    test "_|_, then (_|_ -> _|_): a proof" (given hyps two) (chain hyps (In (Cons (both, Cons (Bottom, Nil)), d)));
    test "(_|_ -> _|_) alone: no proof, since its premise does not occur" (given hyps refused) (chain hyps (Not (In (alone, d))));
    finish ()
  end;
