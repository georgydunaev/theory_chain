(* theory_chain/Stage00/workshop/definition_parameters/logic.ML: the coded logic with defined names that have
   parameters. Load after ../deduction/logic.ML and ../deduction/proof.ML; the comments in ../deduction/logic.ML explain
   the codes and the words GOAL, INVARIANT, MUST FAIL.

   The old system is that of ../deduction/logic.ML: Fm, Nf, Ff, Su, Pr, with the variables w. The new one has only the
   variables w0, a part of w, and more formulas: Named (d, l), a name d with the variables in the list l. Its relations
   Fm', Nf', Ff', Su', Pr' have the clauses of the old ones, with w0 for w and the new relations in the premises, and the
   clauses written here. So the two systems differ only in what is written in this file.
     w0: the variables of the new system. A proof is finite, so there are always variables outside w0 for the templates
     n0: the names            g0: the formulas Named (d, l) that are allowed: those with the right number of variables
     c0: the definitions, as formulas (Named (d, l) -> p)
     e0: the templates, as formulas (Named (d, l) -> p). p is what the name means, in the old system, for the parameters
         l; its other variables are not in w0, so nothing is captured when variables of w0 are put for the parameters
     t: the further axioms of the old system    s: the further axioms of the new system *)
structure Logic =
struct
  open Logic
  local
    open BaseLanguage BaseInference Inductive
    val P = Var o v
    fun clause name vars prems args : rule = {name = name, vars = vars, prems = prems, args = args}
    val (p, q, p2, q2) = (P "p1", P "q1", P "p2", P "q2")
    val (l, a, b, k) = (P "l1", P "a1", P "b1", P "k1")
    val old = [Fm, Nf, Ff, Su, Pr]
    fun new_name m = if List.exists (fn r : relation => #meta r = m) old then m ^ "'" else m
    (* the new relations for the old ones in a condition *)
    fun renew f =
      case f of
        Meta (m, ts) => Meta (new_name m, ts) | Imp (a, b) => Imp (renew a, renew b) | All a => All (renew a) | _ => f
    fun extended (r : relation) more : relation =
      let fun new c =
            let val {name, vars, prems, args} = put_rule [("t", v "s"), ("w", v "w0")] c
            in clause name vars (List.map (fn Cond f => Cond (renew f) | rec_us => rec_us) prems) args end
      in {meta = new_name (#meta r), params = #params r, args = #args r, rules = List.map new (#rules r) @ more} end
    fun is m us = Cond (Meta (m, List.map code us))
    fun variable x = Cond (mem (v x) w)
    fun name x = Cond (mem (v x) (v "n0"))
  in
    val _ = globals := ["w", "t", "s", "w0", "n0", "g0", "c0", "e0"]
    val w0 = v "w0"
    fun new_variable x = Cond (mem (v x) w0)
    fun own_variable x = Cond (neg (mem (v x) w0))
    fun named d l = Named (v d, l)

    (* ---- lists of variables of the new system ---- *)
    (* GOAL        l is a finite list of variables of the new system *)
    val Va : relation = {meta = "Va", params = [], args = ["l"], rules =
      [clause "nil" [] [] [Nil], clause "cons" ["k1", "l1"] [new_variable "k1", Rec [l]] [Cons (k, l)]]}
    (* GOAL        the variable i is not in the list l
       MUST FAIL   i is not in the list i, j
       CHECKED BY  "i is free in d(i, j)" *)
    val No : relation = {meta = "No", params = ["i"], args = ["l"], rules =
      [clause "nil" [] [new_variable "i"] [Nil],
       clause "cons" ["k1", "l1"] [new_variable "i", new_variable "k1", is "Va" [l], Cond (differ (v "k1") (v "i")), Rec [l]] [Cons (k, l)]]}
    (* GOAL        m is the list l with j for each i
       CHECKED BY  "d(i, j) with k for i is d(k, j)" *)
    val Sb : relation = {meta = "Sb", params = ["j", "i"], args = ["l", "m"], rules =
      [clause "nil" [] [new_variable "j", new_variable "i"] [Nil, Nil],
       clause "cons" ["a1", "l1", "b1", "m1"]
         [new_variable "j", new_variable "i", new_variable "a1", new_variable "b1", is "Va" [l], is "Va" [P "m1"],
          Cond (becomes (v "j", v "i") (v "a1") (v "b1")), Rec [l, P "m1"]] [Cons (a, l), Cons (b, P "m1")]]}

    (* ---- the new system ---- *)
    (* GOAL        x is a formula of the new system *)
    val Fn = extended Fm [clause "named" ["d1", "l1"] [name "d1", is "Va" [l], Cond (mem (code (named "d1" l)) (v "g0"))] [named "d1" l]]
    val atom = is "Fm'" [named "d1" l]
    val head = [name "d1", is "Va" [l], atom]
    (* the free variables of d(x, y, ...) are x, y, ... *)
    val Nn = extended Nf [clause "named" ["d1", "l1"] (new_variable "i" :: head @ [is "No" [P "i", l]]) [named "d1" l]]
    val variables = [new_variable "j", new_variable "i"]
    val Fr = extended Ff [clause "named" ["d1", "l1"] (variables @ head) [named "d1" l]]
    val Sn = extended Su [clause "named" ["d1", "l1", "m1"]
      (variables @ head @ [is "Va" [P "m1"], is "Fm'" [named "d1" (P "m1")], is "Sb" [P "j", P "i", l, P "m1"]])
      [named "d1" l, named "d1" (P "m1")]]
    (* GOAL        x is provable in the new system: the name and its definition imply each other. The kernel has them joined
                   with "and": define (d, [x, y, ...], p) in Stage00/kernel.ML
       CHECKED BY  the theorem nothing_new *)
    val definition = [is "Fm'" [p], is "Fm'" [q], Cond (mem (code (To (p, q))) (v "c0"))]
    val Pn = extended Pr [clause "unfold" ["p1", "q1"] definition [To (p, q)], clause "fold" ["p1", "q1"] definition [To (q, p)]]
    (* GOAL        x is a formula of both systems: without defined names, with variables of the new system *)
    val Fb : relation = {meta = "Fb", params = [], args = ["x"], rules = List.map (put_rule [("w", w0)]) (#rules Fm)}

    (* ---- the translation ---- *)
    (* GOAL        a is what is put for the variable i of a template: the variable in the list m at the place where the list
                   l of the parameters has i; i itself, if i is no variable of the new system
       INVARIANT   there is at most one a
       CHECKED BY  the theorem value_unique *)
    val Vl : relation = {meta = "Vl", params = [], args = ["l", "m", "i", "a"], rules =
      [clause "own" ["l1", "m1", "i1"] [is "Va" [l], is "Va" [P "m1"], variable "i1", own_variable "i1"] [l, P "m1", P "i1", P "i1"],
       clause "here" ["k1", "l1", "a1", "m1"] [is "Va" [l], is "Va" [P "m1"], new_variable "k1", new_variable "a1"]
         [Cons (k, l), Cons (a, P "m1"), k, a],
       clause "later" ["k1", "l1", "b1", "m1", "i1", "a1"]
         [is "Va" [l], is "Va" [P "m1"], new_variable "k1", new_variable "b1", new_variable "i1", new_variable "a1",
          Cond (differ (v "k1") (v "i1")), Rec [l, P "m1", P "i1", a]] [Cons (k, l), Cons (b, P "m1"), P "i1", a]]}
    fun value i a = is "Vl" [P "l", P "m", P i, P a]
    (* GOAL        y is the template x with the variables in the list m for the parameters in the list l
       INVARIANT   there is at most one y. No quantifier of x has a variable of the new system
       MUST FAIL   a quantifier with a variable of the new system: it could capture a variable of m
       CHECKED BY  the theorem instance_unique; "the variables are put for the parameters all at once ...", "no template has a quantifier over i" *)
    val Is : relation = {meta = "Is", params = ["l", "m"], args = ["x", "y"], rules =
      List.map (fn {name, vars, prems, args} => clause name vars (is "Va" [P "l"] :: is "Va" [P "m"] :: prems) args)
      [clause "falsum" [] [] [Falsum, Falsum],
       clause "member" ["i1", "j1", "a1", "b1"]
         [variable "i1", variable "j1", variable "a1", variable "b1", value "i1" "a1", value "j1" "b1"]
         [Member (v "i1", v "j1"), Member (v "a1", v "b1")],
       clause "to" ["p1", "q1", "p2", "q2"] [formula p, formula q, formula p2, formula q2, Rec [p, p2], Rec [q, q2]] [To (p, q), To (p2, q2)],
       clause "forall" ["k1", "p1", "p2"] [variable "k1", own_variable "k1", formula p, formula p2, Rec [p, p2]]
         [Forall (v "k1", p), Forall (v "k1", p2)]]}
    (* GOAL        the translation: y is x with an instance of its template for each defined name
       INVARIANT   for every formula x of the new system there is exactly one y, a formula of the old system
       MUST FAIL   the name stays
       CHECKED BY  the theorems translation_exists, translation_unique; "the name does not stay ..." *)
    val Tr : relation = {meta = "Tr", params = [], args = ["x", "y"], rules =
      [clause "falsum" [] [] [Falsum, Falsum],
       clause "member" ["i1", "j1"] [new_variable "i1", new_variable "j1"] [Member (v "i1", v "j1"), Member (v "i1", v "j1")],
       clause "to" ["p1", "q1", "p2", "q2"] [is "Fm'" [p], is "Fm'" [q], formula p2, formula q2, Rec [p, p2], Rec [q, q2]] [To (p, q), To (p2, q2)],
       clause "forall" ["i1", "p1", "p2"] [new_variable "i1", is "Fm'" [p], formula p2, Rec [p, p2]] [Forall (v "i1", p), Forall (v "i1", p2)],
       clause "named" ["d1", "l1", "k1", "p1", "p2"]        (* k1: the parameters of the template p1 *)
         (head @ [is "Va" [k], formula p, formula p2, Cond (mem (code (To (named "d1" k, p))) (v "e0")), is "Is" [k, l, p, p2]]) [named "d1" l, p2]]}

    (* ---- what the theorem assumes ---- *)
    fun tr x y = Meta ("Tr", [code x, code y])
    val new_variables_are_variables = all "i'" (Imp (mem (v "i'") w0, mem (v "i'") w))
    (* a name has only one template *)
    val one_template =
      let fun template l x = mem (code (To (Named (v "d'", P l), P x))) (v "e0")
      in alls ["d'", "l'", "x'", "m'", "y'"] (imps [template "l'" "x'", template "m'" "y'"] (conj (eq (v "l'") (v "m'")) (eq (v "x'") (v "y'")))) end
    (* ... and the template has an instance for each allowed list of variables *)
    val names_translate = alls ["d'", "l'"] (Imp (Meta ("Fm'", [code (Named (v "d'", P "l'"))]), ex "y'" (tr (Named (v "d'", P "l'")) (P "y'"))))
    (* the old system proves that a definition is true for the templates *)
    val definitions_translate = alls ["x'", "y'", "x2'", "y2'"]
      (imps [mem (code (To (P "x'", P "y'"))) (v "c0"), tr (P "x'") (P "x2'"), tr (P "y'") (P "y2'")]
        (conj (Meta ("Pr", [code (To (P "x2'", P "y2'"))])) (Meta ("Pr", [code (To (P "y2'", P "x2'"))]))))
    (* the translation of a further axiom is a further axiom. It holds for a scheme like comprehension *)
    val axioms_translate = alls ["x'", "y'"] (imps [mem (v "x'") (v "s"), tr (P "x'") (P "y'")] (mem (v "y'") t))
    val conditions = [new_variables_are_variables, one_template, names_translate, definitions_translate, axioms_translate]

    val relations = old @ [Va, No, Sb, Fn, Nn, Fr, Sn, Pn, Fb, Vl, Is, Tr]
  end
end;
