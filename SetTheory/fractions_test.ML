(* theory_chain/SetTheory/fractions_test.ML: the statements of fractions.ML. Load after fractions.ML and ../Stage01/kernel_test.ML
   (check, finish). *)
structure F = FractionLaws (structure Before = Stage03 structure S = Stage04 val definitions = []);
val _ =
  let
    open Terms CutNames FractionNames
    fun test (name, (th, p)) = check name (List.null (Stage04.assumptions th) andalso Stage04.statement th = p)
    val [a, b, h, k, x, y] = List.map Variable real_names
    fun chain ps q = List.foldr Implies q ps
    fun every p = List.foldr Forall p real_names
    fun inside_all c = Inside (c, Union (k, h))
    (* written out, so that the statements are checked and not only the programs that make them *)
    val real_statements = List.map every
      [chain [each (k, h) Real, Real b, each (k, h) (fn c => Inside (c, b))] (Real (Union (k, h))),
       each (k, h) inside_all,
       Implies (each (k, h) (fn c => Inside (c, b)), Inside (Union (k, h), b)),
       chain [Real a, Real b] (Or (Inside (a, b), Inside (b, a))),
       Implies (In (y, Fractions), Real (Below (Fractions, ByValue) y)),
       chain [In (x, Fractions), In (y, Fractions)]
         (Iff (le ByValue (x, y), Inside (Below (Fractions, ByValue) x, Below (Fractions, ByValue) y)))]
  in
    ListPair.appEq test (List.map (fn s => "fractions: " ^ s) ["two can be compared", "transitive", "between two there is another one"],
      ListPair.zipEq (F.fractions_ordered, order_of_fractions ByValue));
    ListPair.appEq test (List.map (fn s => "real numbers: " ^ s) ["the union of a family with an upper bound is a real number",
      "it is an upper bound", "it is the least one", "two can be compared", "each fraction has a real number", "their order is that of the fractions"],
      ListPair.zipEq (F.reals, real_statements))
  end;
val _ = finish ();
