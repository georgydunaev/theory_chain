(* theory_chain/SetTheory/bounds_test.ML: the statements of bounds.ML. Load after bounds.ML and ../Stage01/kernel_test.ML (check,
   finish). *)
structure SB = SignedBounds (structure Before = Stage03 structure S = Stage04 val definitions = []);
structure RB = RealBounds (structure Before = Stage03 structure S = Stage04 val definitions = []);
val _ =
  let
    open Terms SignedNames BoundNames
    fun all p = List.foldr Forall p bound_names
    fun test name p th = check name (List.null (Stage04.assumptions th) andalso Stage04.statement th = p)
  in
    test "a least upper bound, for cuts with a sign"
      (List.foldr Forall (List.foldr Implies (all (bound_law variables)) (signed_premises variables)) system_names) SB.general;
    test "a least upper bound, for real numbers" (all (bound_law reals)) RB.real_numbers
  end;
val _ = finish ();
