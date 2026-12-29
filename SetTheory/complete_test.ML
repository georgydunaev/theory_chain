(* theory_chain/SetTheory/complete_test.ML: the statement of complete.ML for a small list of rules, one with a condition. Load after
   complete.ML and ../Stage01/kernel_test.ML (check, finish). *)
structure CC = CompleteChecker (structure Before = Stage03 structure S = Stage04 val definitions = []);
val _ =
  let
    open Terms Stage04 Names CodeNames QuantifierNames ProgramNames ProofNames CheckerNames
    val v = Variable
    (* _|_ is given, (p -> q) follows from p and q, and (p, q) follows from p and q if these are different *)
    val rules : rule list = [{variables = [], different = [], premises = [], result = C (0, K No_parts)},
      {variables = ["p", "q"], different = [], premises = [X "p", X "q"], result = C (2, D (X "p", X "q"))},
      {variables = ["p", "q"], different = [(X "p", X "q")], premises = [X "p", X "q"], result = D (X "p", X "q")}]
    val (s, y, x) = (v "m.s", v "m.y", v "m.x")
    val th = CC.complete_law rules
    val p = Forall ("m.x", Implies (In (x, Clauses.Least (List.map rule_clause rules)), Exists ("m.y", Exists ("m.s",
      And (Set y, And (Set s, And (In (Triple (coded (checker rules), s, y), Results), In (Ordered (x, y), Listed))))))))
  in
    check "the checker accepts a proof of what follows from the rules" (List.null (assumptions th) andalso statement th = p);
    finish ()
  end;
