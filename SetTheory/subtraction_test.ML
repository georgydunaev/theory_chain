(* theory_chain/SetTheory/subtraction_test.ML: the statements of subtraction.ML. Load after subtraction.ML and
   ../Stage01/kernel_test.ML (check, finish). *)
structure Minus = Subtraction (structure Before = Stage03 structure S = Stage04 val definitions = []);
val _ =
  let
    open Terms FractionNames RealNames CutDifferenceNames SubtractionNames
    fun test closed name (th, p) = check name (List.null (Stage04.assumptions th) andalso Stage04.statement th = closed p)
    fun all closed name ths ps = ListPair.appEq (fn (i, a) => test closed (name ^ ", law " ^ Int.toString i) a)
      (List.tabulate (List.length ths, fn i => i + 1), ListPair.zipEq (ths, ps))
  in
    all (fn p => p) "what subtraction needs, for fractions" Minus.fractions (difference_premises (Fractions, ByValue, FractionSum, zero_fraction));
    all (fn p => List.foldr Forall p real_difference_names) "subtraction of real numbers" Minus.reals real_difference_laws
  end;
val _ = finish ();
