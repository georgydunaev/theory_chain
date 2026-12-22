(* theory_chain/Stage00/workshop/logic.ML: the coded logic of the first theorem, as lists of clauses.
   Load after inductive.ML. These definitions are what the theorem is about: read them first.

   Three things that must not be confused:
   - Syntax: a variable, a term, a formula of the language that we study. "Free", "not free" and FFI
     ("t is free for x in p") are properties of syntax, and of nothing else.
   - Codes: BASE speaks about classes, not about syntax. So each variable is modelled by a set, an element
     of the class w, and each formula by a set, its code. "code of a variable" is not "variable".
   - Names of BASE, such as i, p, w below: they denote classes.
   The relations below are relations between codes. Nf (i, p) is a statement of BASE about two sets; it
   models "the variable with the code i is not free in the formula with the code p". For classes that are
   no codes it says nothing about syntax, so every clause demands that its parameters are codes of variables.
   That the relations model the intended notions is not proved in BASE: it is checked by reading the
   clauses, and by examples.

   The variables of the language with "=" have their codes in w; those of the language without "=" in w2,
   which contains w and one more element z.
   Codes of formulas:  Falsum: _|_   Same (i, j): (i = j)   Member (i, j): (i in j)   To (p, q): (p -> q)
                       Forall (i, p): (all i p).
   Each relation is the least one that satisfies its clauses. *)
structure Logic =
struct
  local
    open BaseLanguage BaseInference Inductive
  in
    val P = Var o v
    fun differ a b = neg (eq a b)
    fun name_in w x = Cond (mem (v x) w)
    val (w, w2, z) = (v "w", v "w2", v "z")

    (* p and q, p iff q, and the formula that replaces (a = b) *)
    fun And (p, q) = Not (To (p, Not q))
    fun Iff (p, q) = And (To (p, q), To (q, p))
    fun same_elements (k, a, b) = Forall (k, Iff (Member (k, a), Member (k, b)))

    (* the parameters of a relation are codes of variables: a premise of every clause *)
    fun over w ({meta, params, args, rules} : relation) : relation =
      {meta = meta, params = params, args = args, rules = List.map (fn {name, vars, prems, args} : rule =>
        {name = name, vars = vars, args = args, prems = List.map (name_in w) params @ prems}) rules}

    (* codes of formulas: Fm with "=", over w; Gm without "=", over w2 *)
    fun formula_relation meta w with_equality : relation =
      {meta = meta, params = [], args = ["x"], rules =
        [{name = "falsum", vars = [], prems = [], args = [Falsum]}] @
        (if with_equality then
           [{name = "same", vars = ["i1", "j1"], prems = [name_in w "i1", name_in w "j1"], args = [Same (v "i1", v "j1")]}]
         else []) @
        [{name = "member", vars = ["i1", "j1"], prems = [name_in w "i1", name_in w "j1"], args = [Member (v "i1", v "j1")]},
         {name = "to", vars = ["p1", "r1"], prems = [Rec [P "p1"], Rec [P "r1"]], args = [To (P "p1", P "r1")]},
         {name = "forall", vars = ["k1", "p1"], prems = [name_in w "k1", Rec [P "p1"]], args = [Forall (v "k1", P "p1")]}]}
    val Fm = formula_relation "Fm" w true
    val Gm = formula_relation "Gm" w2 false
    fun is m u = Cond (Meta (m, [code u]))

    (* models "the variable i is not free in the formula p"; i and p are codes *)
    fun not_free_relation meta fm w with_equality : relation =
      let fun atom con name = {name = name, vars = ["a1", "b1"], args = [con (v "a1", v "b1")],
            prems = [name_in w "a1", name_in w "b1", Cond (differ (v "a1") (v "i")), Cond (differ (v "b1") (v "i"))]} in
      {meta = meta, params = ["i"], args = ["x"], rules =
        [{name = "falsum", vars = [], prems = [], args = [Falsum]}] @
        (if with_equality then [atom Same "same"] else []) @
        [atom Member "member",
         {name = "to", vars = ["p1", "r1"], args = [To (P "p1", P "r1")],
          prems = [is fm (P "p1"), is fm (P "r1"), Rec [P "p1"], Rec [P "r1"]]},
         {name = "bound", vars = ["p1"], args = [Forall (v "i", P "p1")], prems = [is fm (P "p1")]},
         {name = "forall", vars = ["k1", "p1"], args = [Forall (v "k1", P "p1")],
          prems = [name_in w "k1", is fm (P "p1"), Rec [P "p1"]]}]} end
    val Nf = over w (not_free_relation "Nf" "Fm" w true)
    val Ng = over w2 (not_free_relation "Ng" "Gm" w2 false)

    (* a variable a becomes a2: j if a is i, otherwise a *)
    fun becomes (j, i) a a2 = disj (conj (eq a i) (eq a2 j)) (conj (differ a i) (eq a2 a))
    (* models "j is free for i in p, and q is p[j/i]"; j, i, p, q are codes.
       Under a quantifier (all k ...): if i is not free in the whole formula, nothing changes;
       otherwise k must differ from i and from j. That is the condition FFI. *)
    fun substitution_relation meta fm nf w with_equality : relation =
      let
        val val1 = becomes (v "j", v "i") (v "a1") (v "a2")
        val val2 = becomes (v "j", v "i") (v "b1") (v "b2")
        fun atom con name = {name = name, vars = ["a1", "b1", "a2", "b2"],
          prems = [name_in w "a1", name_in w "b1", name_in w "a2", name_in w "b2", Cond val1, Cond val2],
          args = [con (v "a1", v "b1"), con (v "a2", v "b2")]}
      in
        {meta = meta, params = ["j", "i"], args = ["x", "y"], rules =
          [{name = "falsum", vars = [], prems = [], args = [Falsum, Falsum]}] @
          (if with_equality then [atom Same "same"] else []) @
          [atom Member "member",
           {name = "to", vars = ["p1", "r1", "p2", "r2"], args = [To (P "p1", P "r1"), To (P "p2", P "r2")],
            prems = [is fm (P "p1"), is fm (P "r1"), is fm (P "p2"), is fm (P "r2"), Rec [P "p1", P "p2"], Rec [P "r1", P "r2"]]},
           {name = "none", vars = ["k1", "p1"], args = [Forall (v "k1", P "p1"), Forall (v "k1", P "p1")],
            prems = [name_in w "k1", is fm (P "p1"), Cond (Meta (nf, [v "i", code (Forall (v "k1", P "p1"))]))]},
           {name = "forall", vars = ["k1", "p1", "p2"], args = [Forall (v "k1", P "p1"), Forall (v "k1", P "p2")],
            prems = [name_in w "k1", Cond (differ (v "k1") (v "i")), Cond (differ (v "k1") (v "j")),
                     is fm (P "p1"), is fm (P "p2"), Rec [P "p1", P "p2"]]}]}
      end
    val Sf = over w (substitution_relation "Sf" "Fm" "Nf" w true)
    val Sg = over w2 (substitution_relation "Sg" "Gm" "Ng" w2 false)

    (* models "q is p with every (a = b) rewritten as (all z ((z in a) <-> (z in b)))"; p, q are codes *)
    val Tr : relation =
      {meta = "Tr", params = [], args = ["x", "y"], rules =
        [{name = "falsum", vars = [], prems = [], args = [Falsum, Falsum]},
         {name = "same", vars = ["a1", "b1"], prems = [name_in w "a1", name_in w "b1"],
          args = [Same (v "a1", v "b1"), same_elements (z, v "a1", v "b1")]},
         {name = "member", vars = ["a1", "b1"], prems = [name_in w "a1", name_in w "b1"],
          args = [Member (v "a1", v "b1"), Member (v "a1", v "b1")]},
         {name = "to", vars = ["p1", "r1", "p2", "r2"], args = [To (P "p1", P "r1"), To (P "p2", P "r2")],
          prems = [is "Fm" (P "p1"), is "Fm" (P "r1"), is "Gm" (P "p2"), is "Gm" (P "r2"), Rec [P "p1", P "p2"], Rec [P "r1", P "r2"]]},
         {name = "forall", vars = ["k1", "p1", "p2"], args = [Forall (v "k1", P "p1"), Forall (v "k1", P "p2")],
          prems = [name_in w "k1", is "Fm" (P "p1"), is "Gm" (P "p2"), Rec [P "p1", P "p2"]]}]}

    (* codes of provable formulas: the axioms of logic, the formulas in t, modus ponens, generalisation *)
    fun provable_relation meta fm nf sub w t extra : relation =
      {meta = meta, params = [], args = ["x"], rules =
        [{name = "axiom", vars = ["p1"], args = [P "p1"], prems = [is fm (P "p1"), Cond (mem (v "p1") t)]},
         {name = "weakening", vars = ["p1", "q1"], args = [To (P "p1", To (P "q1", P "p1"))],
          prems = [is fm (P "p1"), is fm (P "q1")]},
         {name = "frege", vars = ["p1", "q1", "r1"], prems = [is fm (P "p1"), is fm (P "q1"), is fm (P "r1")],
          args = [To (To (P "p1", To (P "q1", P "r1")), To (To (P "p1", P "q1"), To (P "p1", P "r1")))]},
         {name = "double_negation", vars = ["p1"], args = [To (Not (Not (P "p1")), P "p1")], prems = [is fm (P "p1")]},
         (* (all i p) -> p[j/i], if j is free for i in p *)
         {name = "instantiation", vars = ["i1", "j1", "p1", "q1"], args = [To (Forall (v "i1", P "p1"), P "q1")],
          prems = [name_in w "i1", name_in w "j1", is fm (P "p1"), is fm (P "q1"),
                   Cond (Meta (sub, [v "j1", v "i1", v "p1", v "q1"]))]},
         (* (all i (p -> q)) -> (p -> (all i q)), if i is not free in p *)
         {name = "quantified_implication", vars = ["i1", "p1", "q1"],
          args = [To (Forall (v "i1", To (P "p1", P "q1")), To (P "p1", Forall (v "i1", P "q1")))],
          prems = [name_in w "i1", is fm (P "p1"), is fm (P "q1"), Cond (Meta (nf, [v "i1", v "p1"]))]},
         {name = "mp", vars = ["p1", "r1"], args = [P "r1"], prems = [is fm (P "p1"), is fm (P "r1"), Rec [P "p1"], Rec [To (P "p1", P "r1")]]},
         {name = "gen", vars = ["i1", "p1"], args = [Forall (v "i1", P "p1")], prems = [name_in w "i1", is fm (P "p1"), Rec [P "p1"]]}]
        @ extra}
    (* the axiom that defines "=": (a = b) <-> (all k ((k in a) <-> (k in b))) *)
    val definition_of_equality : rule =
      {name = "definition_of_equality", vars = ["a1", "b1", "k1"],
       prems = [name_in w "a1", name_in w "b1", name_in w "k1", Cond (differ (v "k1") (v "a1")), Cond (differ (v "k1") (v "b1"))],
       args = [Iff (Same (v "a1", v "b1"), same_elements (v "k1", v "a1", v "b1"))]}
    val Pe = provable_relation "Pe" "Fm" "Nf" "Sf" w (v "t") [definition_of_equality]   (* with "=" *)
    val Pm = provable_relation "Pm" "Gm" "Ng" "Sg" w2 (v "u") []                        (* without "=" *)
  end
end;
