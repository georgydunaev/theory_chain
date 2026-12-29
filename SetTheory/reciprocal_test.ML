(* theory_chain/SetTheory/reciprocal_test.ML: the statements of reciprocal.ML. Load after reciprocal.ML and
   ../Stage01/kernel_test.ML (check, finish). *)
structure CR = CutReciprocals (structure Before = Stage03 structure S = Stage04 val definitions = []);
val _ =
  let
    open Terms ReciprocalNames
    val premises = reciprocal_premises (Variable "f", Variable "r", Variable "s", Variable "m", Variable "n", Variable "i")
    fun whole p = List.foldr Forall (List.foldr Implies p premises) reciprocal_names
    fun test (p, th) = check "the reciprocal of a cut" (List.null (Stage04.assumptions th) andalso Stage04.statement th = whole p)
  in ListPair.appEq test (reciprocal_laws, CR.reciprocals) end;
val _ = finish ();
