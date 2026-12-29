(* theory_chain/SetTheory/provable_test.ML: the statements of provable.ML, and an example. Load after provable.ML and
   ../Stage01/kernel_test.ML (check, finish). *)
structure P = ProvableFormulas (structure Before = Stage03 structure S = Stage04 val definitions = []);
structure ProvableTools = Tools (structure Before = Stage03 structure S = Stage04 val definitions = []);
val _ =
  let
    open Terms Names CodeNames ProvableNames ProvableTools
    fun test name th p = check ("provable: " ^ name) (List.null (Stage04.assumptions th) andalso Stage04.statement th = p)
    val v = Variable
    val [a, p, s, t, w, x] = List.map v ["a", "p", "s", "t", "w", "x"]
    fun formula t = In (t, Formulas w)
    fun provable s x = In (x, Provable (Formulas w, s))
    fun one_more (s, t, a) = Forall ("x", Iff (In (x, t), Or (In (x, s), Equal (x, a))))
    (* for the assumptions {a}: from (a -> a) follows that a is provable from {a}; and back with the deduction theorem *)
    val single = Single a
    val e = EmptyClass
    val h = Stage04.assume (formula a)
    val inside = by [N.member (a, single), N.element_is_set h, Q.reflexive a] (In (a, single))
    val nothing = Stage04.generalisation "x" (by [N.not_in_empty x] (Implies (In (x, e), In (x, single))))
    fun with_premise (h, th) = case Stage04.statement th of
        Implies (p, _) => use (Q.replace [] h p) th | _ => raise Fail "with_premise"
    val from_a = List.foldl with_premise (values P.undo [w, e, single, a, a])
      [h, h, nothing, inside, use h (values P.identity [w, e, a])]
  in
    test "only formulas are provable" P.only_formulas (every ["w", "s", "x"] (Implies (provable s x, formula x)));
    test "(p -> p)" P.identity (every ["w", "s", "p"] (Implies (formula p, provable s (To (p, p)))));
    test "the deduction theorem" P.deduction (every ["w", "s", "t", "a"] (chain [formula a, one_more (s, t, a)]
      (Forall ("x", Implies (provable t x, provable s (To (a, x)))))));
    test "the other direction" P.undo (every ["w", "s", "t", "a", "x"] (chain [formula a, formula x,
      Forall ("x", Implies (In (x, s), In (x, t))), In (a, t), provable s (To (a, x))] (provable t x)));
    test "a is provable from {a}" (Stage04.discharge (formula a) from_a) (Implies (formula a, provable single a))
  end;
val _ = finish ();
