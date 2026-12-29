(* theory_chain/SetTheory/division_test.ML: the statements of division.ML. Load after division.ML and ../Stage01/kernel_test.ML
   (check, finish). *)
structure DC = DividedCuts (structure Before = Stage03 structure S = Stage04 val definitions = []);
structure DR = Division (structure Before = Stage03 structure S = Stage04 val definitions = []);
val _ =
  let
    open Terms SignedNames DivisionNames
    fun all p = List.foldr Forall p division_names
    fun general p = List.foldr Forall (List.foldr Implies (all p) (division_premises variables)) system_names
    fun test kind closed ((name, p), th) = check (kind ^ ": " ^ name) (List.null (Stage04.assumptions th) andalso Stage04.statement th = closed p)
  in
    ListPair.appEq (test "cuts with a sign" general) (division_laws variables, DC.general);
    ListPair.appEq (test "real numbers" all) (division_laws reals, DR.real_numbers)
  end;
val _ = finish ();
