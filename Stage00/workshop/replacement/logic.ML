(* theory_chain/Stage00/workshop/replacement/logic.ML: the coded logic of Stage02, replacement of equivalent formulas.
   Load after ../deduction/logic.ML and ../deduction/proof.ML. It adds two relations to those of
   ../deduction/logic.ML; the comments there explain the codes and the words GOAL, INVARIANT, MUST FAIL. *)
structure Logic =
struct
  open Logic
  local
    open BaseLanguage BaseInference Inductive
    val P = Var o v
    fun clause name vars prems args : rule = {name = name, vars = vars, prems = prems, args = args}
    val (p, q, l) = (P "p1", P "q1", P "l1")
    val (p2, q2) = (P "p2", P "q2")
    val (a, b) = (P "a", P "b")
  in
    (* GOAL        y is x with some occurrences of the formula a replaced by the formula b; no variable that is
                   quantified in x above a replaced occurrence is free in a formula of the list l
       INVARIANT   if (a -> b) and (b -> a) are provable from l in Stage01, then (x -> y) and (y -> x) are
       MUST FAIL   replacement inside (all i ...), if i is free in an assumption
       CHECKED BY  the theorem replacement; "one occurrence may be replaced and another kept",
                   "replacement under a quantifier ..." *)
    val Re : relation = {meta = "Re", params = ["l", "a", "b"], args = ["x", "y"], rules =
      List.map (fn {name, vars, prems, args} => clause name vars (list (P "l") :: formula a :: formula b :: prems) args)
      [clause "same" ["p1"] [formula p] [p, p],
       clause "here" [] [] [a, b],
       clause "to" ["p1", "q1", "p2", "q2"] [formula p, formula q, formula p2, formula q2, Rec [p, p2], Rec [q, q2]] [To (p, q), To (p2, q2)],
       clause "forall" ["i1", "p1", "p2"] [Cond (mem (v "i1") w), formula p, formula p2, Cond (free_in_none (v "i1") (P "l")), Rec [p, p2]]
         [Forall (v "i1", p), Forall (v "i1", p2)]]}
    fun replaced (l, a, b) x y = Meta ("Re", List.map code [l, a, b, x, y])

    (* GOAL        x is provable from the assumptions in the list l, by the rules in Stage02/kernel.ML
       INVARIANT   the clauses are those of Sq and one more
       CHECKED BY  the theorems stage02_to_stage01, stage02_to_stage00 *)
    val Sr : relation = {meta = "Sr", params = [], args = ["l", "x"], rules = #rules Sq @
      [clause "replace" ["l1", "a1", "b1", "p1", "p2"]
         [list l, formula (P "a1"), formula (P "b1"), formula p, formula p2, Rec [l, To (P "a1", P "b1")], Rec [l, To (P "b1", P "a1")],
          Cond (replaced (l, P "a1", P "b1") p p2)] [l, To (p, p2)]]}

    val relations = relations @ [Re, Sr]
  end
end;
