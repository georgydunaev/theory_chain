(* theory_chain/SetTheory/checker_test.ML: the theorem about the checker for a small list of rules, and what the checker answers for a
   correct list of steps and for a wrong one. Load after checker.ML and ../Stage01/kernel_test.ML (check, finish). *)
structure CT = Checker (structure Before = Stage03 structure S = Stage04 val definitions = []);
val _ =
  let
    open Terms Stage04 CT.P.M Names CT.P.M.H CodeNames QuantifierNames ProgramNames ProofNames CheckerNames CT
    fun test name th p = check ("checker: " ^ name) (List.null (assumptions th) andalso statement th = p)
    val v = Variable
    (* _|_ is given, and (p -> q) follows from p and q *)
    val rules : rule list = [{variables = [], different = [], premises = [], result = C (0, K No_parts)},
      {variables = ["p", "q"], different = [], premises = [X "p", X "q"], result = C (2, D (X "p", X "q"))}]
    val programs = [look, loop_program rules]
    val bottom = Pair_tree (Number 0, Nothing)
    fun step (n, values) = Pair_tree (Number n, values)
    fun list ts = List.foldr cons_tree nil_tree ts
    fun answer steps = result_of programs (checker rules) (list steps)
    (* the last step first *)
    val first = step (0, Nothing)
    val good = [step (1, Pair_tree (bottom, bottom)), first]
    val alone = [step (1, Pair_tree (bottom, bottom))]
    val both = Pair_tree (Number 2, Pair_tree (bottom, bottom))
    fun answers name steps result =
      let val (_, th) = answer steps in test name th (In (Triple (coded (checker rules), tree_term (list steps), tree_term (list result)), Results)) end
    val (s, y, x) = (v "m.s", v "m.y", v "m.x")
  in
    test "what occurs in its result follows from the rules" (checker_law rules)
      (every ["m.s", "m.y", "m.x"] (chain [Set s, Set y, Set x, In (Triple (coded (checker rules), s, y), Results), In (Ordered (x, y), Listed)]
        (In (x, Clauses.Least (List.map rule_clause rules)))));
    answers "a correct proof of (_|_ -> _|_)" good [both, bottom];
    answers "the step for (_|_ -> _|_) alone is refused: the result is the empty list" alone [];
    finish ()
  end;
