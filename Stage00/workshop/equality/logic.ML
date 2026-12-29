(* theory_chain/Stage00/workshop/equality/logic.ML: the coded logic of Stage03, equal classes can be exchanged. Load
   after ../replacement/logic.ML and ../replacement/proof.ML. It adds two relations to those of ../replacement/logic.ML;
   the comments in ../deduction/logic.ML explain the codes and the words GOAL, INVARIANT, MUST FAIL. *)
structure Logic =
struct
  open Logic
  local
    open BaseLanguage BaseInference Inductive
    val P = Var o v
    fun clause name vars prems args : rule = {name = name, vars = vars, prems = prems, args = args}
    val (p, q, l, p2, q2) = (P "p1", P "q1", P "l1", P "p2", P "q2")
  in
    (* the formula (i = j), with the bound variable k: (all k ((k in i) iff (k in j))), where (a iff b) is
       (not ((a -> b) -> (not (b -> a)))). Language.Same (i, j) of the kernel, but with any k other than i and j *)
    fun both_ways (a, b) = Not (To (To (a, b), Not (To (b, a))))
    fun same k (i, j) = Forall (k, both_ways (Member (k, i), Member (k, j)))

    (* GOAL        y is x with some free occurrences of the variable i replaced by the variable j; no replaced
                   occurrence is inside (all i ...) or (all j ...)
       INVARIANT   if (i = j), then (x -> y) and (y -> x)
       MUST FAIL   replacement inside (all j ...): there the new j would be bound
       CHECKED BY  the theorem equal_variables; "one occurrence is replaced, another is kept", "replacement inside
                   (all j ...) is impossible" *)
    val Le : relation =
      let val (i, j) = (v "i", v "j")
      in {meta = "Le", params = ["i", "j"], args = ["x", "y"], rules =
        List.map (fn {name, vars, prems, args} => clause name vars (name_in_w "i" :: name_in_w "j" :: prems) args)
        [clause "same" ["p1"] [formula p] [p, p],
         clause "left" ["c1"] [name_in_w "c1"] [Member (i, v "c1"), Member (j, v "c1")],
         clause "right" ["c1"] [name_in_w "c1"] [Member (v "c1", i), Member (v "c1", j)],
         clause "both" [] [] [Member (i, i), Member (j, j)],
         clause "to" ["p1", "q1", "p2", "q2"] [formula p, formula q, formula p2, formula q2, Rec [p, p2], Rec [q, q2]] [To (p, q), To (p2, q2)],
         clause "forall" ["k1", "p1", "p2"]
           [name_in_w "k1", Cond (differ (v "k1") (v "i")), Cond (differ (v "k1") (v "j")), formula p, formula p2, Rec [p, p2]]
           [Forall (v "k1", p), Forall (v "k1", p2)]]} end
    fun exchanged (i, j) x y = Meta ("Le", [i, j, code x, code y])

    (* GOAL        x is provable from the assumptions in the list l, by the rules in Stage03/kernel.ML
       INVARIANT   the clauses are those of Sr and one more
       CHECKED BY  the theorem stage03_to_stage02 *)
    val Sl : relation = {meta = "Sl", params = [], args = ["l", "x"], rules = #rules Sr @
      [clause "equal" ["l1", "i1", "j1", "k1", "p1", "p2"]
         [list l, name_in_w "i1", name_in_w "j1", name_in_w "k1", Cond (differ (v "k1") (v "i1")), Cond (differ (v "k1") (v "j1")),
          formula p, formula p2, Cond (exchanged (v "i1", v "j1") p p2)]
         [l, To (same (v "k1") (v "i1", v "j1"), To (p, p2))]]}

    (* What the theorem assumes about the further axioms t: extensionality, for all variables. Stage01 proves
       ((i = j) -> ((i in c) -> (j in c))) without assumptions. *)
    val extensional =
      let val (i, j, c, k) = (v "i", v "j", v "c", v "k")
      in alls ["i", "j", "c", "k"] (imps [mem i w, mem j w, mem c w, mem k w, differ k i, differ k j]
           (Meta ("Sq", [code Nil, code (To (same k (i, j), To (Member (i, c), Member (j, c))))]))) end
    val conditions = [extensional]

    val relations = relations @ [Le, Sl]
  end
end;
