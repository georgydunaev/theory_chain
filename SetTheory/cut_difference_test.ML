(* theory_chain/SetTheory/cut_difference_test.ML: the statements of cut_difference.ML. Load after cut_difference.ML and
   ../Stage01/kernel_test.ML (check, finish). *)
structure CD = CutDifferences (structure Before = Stage03 structure S = Stage04 val definitions = []);
val _ =
  let
    open Terms CutDifferenceNames
    val premises = difference_premises (Variable "f", Variable "r", Variable "o", Variable "n")
    fun test (name, (th, p)) = check ("subtraction of cuts: " ^ name) (List.null (Stage04.assumptions th) andalso
      Stage04.statement th = List.foldr Forall (List.foldr Implies p premises) difference_names)
  in
    ListPair.appEq test (["b - a is a cut", "a + (b - a) = b", "b - a is empty if b is inside a", "a summand can be cancelled, inside",
      "a summand can be cancelled, equal"], ListPair.zipEq (CD.differences, difference_laws))
  end;
val _ = finish ();
