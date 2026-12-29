(* theory_chain/SetTheory/nothing_new_test.ML: the statement of nothing_new.ML, written with the names of the definitions. Load after
   nothing_new.ML and ../Stage01/kernel_test.ML (check, finish). *)
structure NT = NothingNew (structure Before = Stage03 structure S = Stage04 val definitions = []);
val _ =
  let
    open Terms Stage04 Names CodeNames QuantifierNames SequentNames ReplacementNames LeibnizNames ExpressionNames ShapeNames
    val v = Variable
    val (u, w, s, x) = (v "u", v "w", v "s", v "k.x")
    val names = List.map v ["n0", "n1", "n2", "n3"]
    fun every xs p = List.foldr Forall p xs
    fun chain ps q = List.foldr Implies q ps
    val fresh = List.concat (List.map (fn n => [In (n, w), Not (In (n, u))]) names)
    val different = List.concat (List.map (fn a => List.mapPartial (fn b => if a = b then NONE else SOME (Not (Equal (a, b)))) names) names)
    val stage01 = Stage01Theorems w s
    val statement_here =
      every ["u", "w", "s", "n0", "n1", "n2", "n3"] (chain
        (Forall ("k.x", Implies (In (x, u), In (x, w))) :: fresh @ different @
         [no_class_is_a_variable (u, Expressions u), extensional (w, stage01), comprehension (w, QFormulas w, NotFree w, stage01)])
        (Forall ("k.x", Implies (In (x, QFormulas u), Implies (In (Ordered (Nil, x), Stage04Theorems (u, w) s), In (Ordered (Nil, x), stage01))))))
  in
    check "what Stage04 proves about formulas without class terms is a theorem of Stage01, if extensionality and comprehension are provable"
      (List.null (assumptions NT.stage04_nothing_new) andalso statement NT.stage04_nothing_new = statement_here);
    finish ()
  end;
