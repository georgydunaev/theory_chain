(* theory_chain/Stage00/workshop/definition/logic.ML: the coded logic with a defined name. Load after
   ../deduction/logic.ML and ../deduction/proof.ML; the comments in ../deduction/logic.ML explain the codes and the
   words GOAL, INVARIANT, MUST FAIL.

   The old system is that of ../deduction/logic.ML: Fm, Nf, Ff, Su, Pr. The new one has one more formula, Defined, a
   name without parameters that abbreviates the formula d. Its relations Fm', Nf', Ff', Su', Pr' have the clauses of
   the old ones, with the new relations in the premises, and the clauses written here. So the two systems differ
   only in what is written in this file.
     d: the code of a formula of the old system without free variables
     t: the further axioms of the old system    s: the further axioms of the new system *)
structure Logic =
struct
  open Logic
  local
    open BaseLanguage BaseInference Inductive
    val P = Var o v
    fun clause name vars prems args : rule = {name = name, vars = vars, prems = prems, args = args}
    val (p, q, p2, q2) = (P "p1", P "q1", P "p2", P "q2")
    val old = [Fm, Nf, Ff, Su, Pr]
    fun new_name m = if List.exists (fn r : relation => #meta r = m) old then m ^ "'" else m
    (* the new relations for the old ones in a condition *)
    fun renew f =
      case f of
        Meta (m, ts) => Meta (new_name m, ts) | Imp (a, b) => Imp (renew a, renew b) | All a => All (renew a) | _ => f
    fun extended (r : relation) more : relation =
      let fun new c =
            let val {name, vars, prems, args} = put_rule [("t", v "s")] c
            in clause name vars (List.map (fn Cond f => Cond (renew f) | rec_us => rec_us) prems) args end
      in {meta = new_name (#meta r), params = #params r, args = #args r, rules = List.map new (#rules r) @ more} end
    fun is m u = Cond (Meta (m, [code u]))
  in
    val _ = globals := ["w", "t", "s", "d"]
    val d = P "d"
    (* GOAL        x is a formula of the new system
       MUST FAIL   the defined name is a formula of the old system
       CHECKED BY  "the defined name is no formula of the old system" *)
    val Fn = extended Fm [clause "defined" [] [] [Defined]]
    (* no variable is free in the defined name *)
    val Nn = extended Nf [clause "defined" [] [Cond (mem (v "i") w)] [Defined]]
    val variables = [Cond (mem (v "j") w), Cond (mem (v "i") w)]
    val Fr = extended Ff [clause "defined" [] variables [Defined]]
    val Sn = extended Su [clause "defined" [] variables [Defined, Defined]]
    (* GOAL        x is provable in the new system: the name and d imply each other. The kernel has them joined with
                   "and": define ("name", [], d) in Stage00/kernel.ML
       CHECKED BY  the theorem nothing_new; "a theorem with the defined name" *)
    val Pn = extended Pr [clause "unfold" [] [is "Fm'" d] [To (Defined, d)], clause "fold" [] [is "Fm'" d] [To (d, Defined)]]

    (* GOAL        the translation: y is x with d for each occurrence of the name
       INVARIANT   for every formula x of the new system there is exactly one y, a formula of the old system
       MUST FAIL   the name stays
       CHECKED BY  the theorems translation_exists, translation_unique; "the name in a formula becomes d", "the name does not stay" *)
    val Tr : relation = {meta = "Tr", params = [], args = ["x", "y"], rules =
      [clause "falsum" [] [] [Falsum, Falsum],
       clause "member" ["i1", "j1"] [Cond (mem (v "i1") w), Cond (mem (v "j1") w)] [Member (v "i1", v "j1"), Member (v "i1", v "j1")],
       clause "to" ["p1", "q1", "p2", "q2"] [is "Fm'" p, is "Fm'" q, is "Fm" p2, is "Fm" q2, Rec [p, p2], Rec [q, q2]] [To (p, q), To (p2, q2)],
       clause "forall" ["i1", "p1", "p2"] [Cond (mem (v "i1") w), is "Fm'" p, is "Fm" p2, Rec [p, p2]] [Forall (v "i1", p), Forall (v "i1", p2)],
       clause "defined" [] [is "Fm" d] [Defined, d]]}

    (* what the theorem assumes about d, s and t *)
    val d_is_formula = Meta ("Fm", [v "d"])
    val d_is_closed = all "i'" (Imp (mem (v "i'") w, Meta ("Nf", [v "i'", v "d"])))
    (* the translation of a further axiom is a further axiom. It holds for a scheme like comprehension: the
       translation of an instance is an instance *)
    val axioms_translate = alls ["x'", "y'"] (imps [mem (v "x'") (v "s"), Meta ("Tr", [v "x'", v "y'"])] (mem (v "y'") t))
    val conditions = [d_is_formula, d_is_closed, axioms_translate]

    val relations = old @ [Fn, Nn, Fr, Sn, Pn, Tr]
  end
end;
