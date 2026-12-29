(* theory_chain/SetTheory/distributive_test.ML: the statements of distributive.ML. Load after distributive.ML and
   ../Stage01/kernel_test.ML (check, finish). *)
structure D = Distributive (structure Before = Stage03 structure S = Stage04 val definitions = []);
val _ =
  let
    open Terms RealNames DistributiveNames
    fun test (name, th, p) = check name (List.null (Stage04.assumptions th) andalso Stage04.statement th = p)
    val [a, b, c] = List.map Variable ["a", "b", "c"]
  in
    test ("the distributive law for cuts", D.general, List.foldr Forall general_law general_names);
    test ("a * (b + c) = a * b + a * c for real numbers", D.reals, Forall ("a", Forall ("b", Forall ("c",
      Equal (RealProduct (a, RealSum (b, c)), RealSum (RealProduct (a, b), RealProduct (a, c)))))))
  end;
val _ = finish ();
