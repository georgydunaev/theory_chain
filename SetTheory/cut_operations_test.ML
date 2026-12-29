(* theory_chain/SetTheory/cut_operations_test.ML: the statements of cut_operations.ML. Load after cut_operations.ML and
   ../Stage01/kernel_test.ML (check, finish). *)
structure CO = CutOperations (structure Before = Stage03 structure S = Stage04 val definitions = []);
val _ =
  let
    open Terms CutOperationNames
    val laws = operation_laws (Variable "f", Variable "r", Variable "o")
    fun test (name, (th, p)) = check ("operations on cuts: " ^ name) (List.null (Stage04.assumptions th) andalso
      Stage04.statement th = List.foldr Forall (List.foldr Implies p laws) operation_names)
  in
    ListPair.appEq test (["the result is a cut", "commutative", "associative", "keeps the order", "neutral element", "cuts of elements"],
      ListPair.zipEq (CO.combined, combined_laws))
  end;
val _ = finish ();
