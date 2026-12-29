(* theory_chain/SetTheory/real_numbers_test.ML: the statements of real_numbers.ML. Load after real_numbers.ML and
   ../Stage01/kernel_test.ML (check, finish). *)
structure R = RealNumbers (structure Before = Stage03 structure S = Stage04 val definitions = []);
val _ =
  let
    open Terms FractionNames CutOperationNames RealNames
    fun test closed name (th, p) = check name (List.null (Stage04.assumptions th) andalso Stage04.statement th = closed p)
    fun laws (o', e) = operation_laws (Fractions, ByValue, o') @ [neutral (Fractions, ByValue, o') e]
    fun all closed name ths ps = ListPair.appEq (fn (i, a) => test closed (name ^ ", law " ^ Int.toString i) a)
      (List.tabulate (List.length ths, fn i => i + 1), ListPair.zipEq (ths, ps))
    fun every p = List.foldr Forall p law_names
  in
    all (fn p => p) "sum of fractions" R.sum_of_fractions (laws (FractionSum, zero_fraction));
    all (fn p => p) "product of fractions" R.product_of_fractions (laws (FractionProduct, one_fraction));
    all every "sum of real numbers" R.sum_of_reals sum_laws;
    all every "product of real numbers" R.product_of_reals product_laws
  end;
val _ = finish ();
