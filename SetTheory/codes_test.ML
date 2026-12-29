(* theory_chain/SetTheory/codes_test.ML: the statements of codes.ML. Load after codes.ML and ../Stage01/kernel_test.ML (check,
   finish). *)
structure CodeTheorems = Codes (structure Before = Stage03 structure S = Stage04 val definitions = []);
val _ =
  let
    open Terms CodeNames
    fun test name th p = check ("codes: " ^ name) (List.null (Stage04.assumptions th) andalso Stage04.statement th = p)
    fun found name = List.find (fn (n, _) => n = name)
    fun theorem name ths = #2 (valOf (found name ths))
    fun every xs p = List.foldr Forall p xs
    fun chain ps q = List.foldr Implies q ps
    val v = Variable
    val sets = List.map (Set o v)
    val [i, i', p, q, p', q', w] = List.map v ["i", "i'", "p", "q", "p'", "q'", "w"]
  in
    test "the code of (p -> q) is a set" (List.nth (CodeTheorems.sets, 2)) (every ["p", "q"] (chain (sets ["p", "q"]) (Set (To (p, q)))));
    test "equal codes of implications" (theorem "->" CodeTheorems.equal_parts) (every ["p", "q", "p'", "q'"]
      (chain (sets ["p", "q", "p'", "q'"] @ [Equal (To (p, q), To (p', q'))]) (And (Equal (p, p'), Equal (q, q')))));
    test "equal letters" (theorem "letter" CodeTheorems.equal_parts) (every ["i", "i'"] (chain (sets ["i", "i'"] @ [Equal (Letter i, Letter i')]) (Equal (i, i'))));
    test "an implication and (all i p) are different" (theorem "-> and all" CodeTheorems.different) (every ["p", "q", "i'", "p'"]
      (chain (sets ["p", "q", "i'", "p'"]) (Not (Equal (To (p, q), All (i', p'))))));
    check "codes: 10 pairs of different kinds, 4 kinds with parts" (List.length CodeTheorems.different = 10 andalso List.length CodeTheorems.equal_parts = 4
      andalso List.all (fn (_, th) => List.null (Stage04.assumptions th)) (CodeTheorems.different @ CodeTheorems.equal_parts));
    ListPair.appEq (fn (th, c) => test "the formulas are closed" th (Forall ("w", Clauses.formula (Formulas w) c)))
      (CodeTheorems.formulas_closed, formula_clauses w);
    test "the parts of an implication" CodeTheorems.parts_of_to (every ["w", "p", "q"]
      (chain (sets ["p", "q"] @ [In (To (p, q), Formulas w)]) (And (In (p, Formulas w), In (q, Formulas w)))))
  end;
val _ = finish ();
