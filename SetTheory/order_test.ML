(* theory_chain/SetTheory/order_test.ML: the statements of order.ML. Load after order.ML and ../Stage01/kernel_test.ML (check, finish). *)
structure O = Order (structure Before = Stage03 structure S = Stage04 val definitions = []);
val _ =
  let
    open Terms NumberNames ArithmeticNames OrderNames
    fun test name (th, p) = check name (List.null (Stage04.assumptions th) andalso Stage04.statement th = p)
    fun all names ths ps = ListPair.appEq (fn (name, a) => test ("order: " ^ name) a) (names, ListPair.zipEq (ths, ps))
  in
    all ["a summand can be cancelled", "a factor that is not 0 can be cancelled"] O.cancellation (cancel_laws Plus Times);
    all ["0 is the least number", "reflexive", "transitive", "antisymmetric", "two numbers can be compared", "adding a number",
         "multiplying by a number"] O.laws_of_order (order_laws Plus Times)
  end;
val _ = finish ();
