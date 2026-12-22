(* theory_chain/Stage00/workshop/deduction_propositional/logic.ML: the coded logic of the deduction theorem for
   propositional logic. Load after hilbert.ML. These definitions are what the theorem is about.

   Fixed names: w is the class of the codes of the propositional letters; s and s2 are classes of assumptions
   (codes of formulas); a is the code of a formula. The condition says: s2 has the elements of s, and a. *)
structure Logic =
struct
  local
    open BaseLanguage BaseInference Inductive
  in
    val P = Var o v
    val (w, s, s2, a) = (v "w", v "s", v "s2", v "a")
    val _ = globals := ["w", "s", "s2", "a"]
    fun is m u = Cond (Meta (m, [code u]))
    val (p, q, r) = (P "p1", P "q1", P "r1")
    fun clause name vars prems args : rule = {name = name, vars = vars, prems = prems, args = args}

    (* codes of formulas *)
    val Fm : relation = {meta = "Fm", params = [], args = ["x"], rules =
      [clause "falsum" [] [] [Falsum], clause "atom" ["i1"] [Cond (mem (v "i1") w)] [Atom (v "i1")],
       clause "to" ["p1", "q1"] [Rec [p], Rec [q]] [To (p, q)]]}

    (* models "x is provable from the assumptions in c" *)
    fun provable_from meta c : relation = {meta = meta, params = [], args = ["x"], rules =
      [clause "assumption" ["p1"] [is "Fm" p, Cond (mem (v "p1") c)] [p],
       clause "weakening" ["p1", "q1"] [is "Fm" p, is "Fm" q] [To (p, To (q, p))],
       clause "frege" ["p1", "q1", "r1"] [is "Fm" p, is "Fm" q, is "Fm" r]
         [To (To (p, To (q, r)), To (To (p, q), To (p, r)))],
       clause "double_negation" ["p1"] [is "Fm" p] [To (Not (Not p), p)],
       clause "mp" ["p1", "q1"] [is "Fm" p, is "Fm" q, Rec [p], Rec [To (p, q)]] [q]]}
    val Ps = provable_from "Ps" s
    val Pt = provable_from "Pt" s2

    val relations = [Fm, Ps, Pt]
    val a_is_formula = Meta ("Fm", [a])
    val one_more = all "x" (iff (mem (v "x") s2) (disj (mem (v "x") s) (eq (v "x") a)))
    val conditions = [a_is_formula, one_more]
  end
end;
