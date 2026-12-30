(* theory_chain/SetTheory/correct_proofs.ML: lists of steps without a wrong step. Load after checker.ML. Definitions only.

   The checker of checker.ML goes on after a wrong step, with the empty list. Here is what a list of steps is that has no wrong step,
   and what it proves, said without a program: a class of pairs (steps, the list of what they prove). *)
structure CorrectNames =
struct
  local
    open Terms Names Symbols CodeNames QuantifierNames ProgramNames ProofNames CheckerNames
    val v = Variable
    val (s, l) = (v "pf.s", v "pf.l")                      (* no variable of a rule has a name with a point *)
    fun all_of ps = case List.rev ps of last :: rest => List.foldl And last rest | [] => Not False
  in
    (* the step with the rule k and variables for the values of its variables. w: how many digits the numbers of the rules have *)
    fun step_term w (k, {variables, ...} : rule) = Ordered (tree_term (digits_tree (digits w k)), tree_term (tuple_tree (List.map (Set_tree o v) variables)))
    fun correct_clause oc w (k, rule as {variables, different, premises, result}) : Clauses.clause =
      {variables = variables @ ["pf.s", "pf.l"],
       side = all_of (List.map (Set o v) variables @ [Set s, Set l] @ List.map (fn (a, b) => Not (Equal (value a, value b))) different @
         List.map (fn a => In (Ordered (value a, l), oc)) premises),
       premises = [Ordered (s, l)], result = Ordered (Cons (step_term w (k, rule), s), Cons (value result, l))}
    (* oc: the class Listed *)
    fun correct_clauses oc rules : Clauses.clause list =
      {variables = [], side = Not False, premises = [], result = Ordered (Nil, Nil)} ::
      List.map (correct_clause oc (width rules)) (ListPair.zip (List.tabulate (List.length rules, fn k => k), rules))
    (* (s, l): each step of the list s is correct, and they prove what is in the list l *)
    fun CorrectSteps rules = Clauses.Least (correct_clauses Listed rules)
  end
end;
