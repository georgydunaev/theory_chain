(* theory_chain/SetTheory/cuts_test.ML: the statements of cuts.ML. Load after cuts.ML and ../Stage01/kernel_test.ML (check, finish). *)
structure C = Cuts (structure Before = Stage03 structure S = Stage04 val definitions = []);
val _ =
  let
    open Terms CutNames
    fun test (name, (th, p)) =
      check ("cuts: " ^ name) (List.null (Stage04.assumptions th) andalso Stage04.statement th = List.foldr Forall p names)
  in
    ListPair.appEq test (["the union of a family with an upper bound", "it is an upper bound", "it is the least one", "two cuts can be compared",
      "the cut of an element", "the cuts of elements are ordered as the elements"], ListPair.zipEq (C.cuts, cut_laws))
  end;
val _ = finish ();
