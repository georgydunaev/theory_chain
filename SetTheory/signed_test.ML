(* theory_chain/SetTheory/signed_test.ML: the statements of signed.ML, the laws of all real numbers. Load after signed.ML and
   ../Stage01/kernel_test.ML (check, finish). *)
structure SC = SignedCuts (structure Before = Stage03 structure S = Stage04 val definitions = []);
structure SN = SignedNumbers (structure Before = Stage03 structure S = Stage04 val definitions = []);
val _ =
  let
    open Terms SignedNames
    fun all p = List.foldr Forall p signed_names
    fun general p = List.foldr Forall (List.foldr Implies (all p) (signed_premises variables)) system_names
    fun test kind closed ((name, p), th) = check (kind ^ ": " ^ name) (List.null (Stage04.assumptions th) andalso Stage04.statement th = closed p)
  in
    ListPair.appEq (test "cuts with a sign" general) (signed_laws variables, SC.general);
    ListPair.appEq (test "real numbers" all) (signed_laws reals, SN.real_numbers)
  end;
val _ = finish ();
