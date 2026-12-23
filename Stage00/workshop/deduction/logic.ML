(* theory_chain/Stage00/workshop/deduction/logic.ML: the coded logics of the deduction theorem. Load after
   hilbert.ML. These definitions are what the theorem is about: read them first.

   Syntax and codes must not be confused. "Free", "not free" and FFI are properties of syntax: of variables and
   formulas. BASE speaks about classes, so each variable is modelled by a set, an element of the class w, and
   each formula by a set, its code. The relations below hold between codes. Each is the least one that
   satisfies its clauses. For sets that are no codes they say nothing about syntax, so every clause demands
   that its parameters are codes.

   Each relation has a comment with these parts:
     GOAL        what the relation is meant to model, in the words of a textbook
     INVARIANT   what must be true of it
     MUST FAIL   a case in which it must not hold
     CHECKED BY  the theorem in proof.ML or the example in examples.ML, accepted by a kernel
   t is the class of the codes of the axioms of set theory, or any other axioms.

   Codes of formulas:  Falsum: _|_   Member (i, j): (i in j)   To (p, q): (p -> q)   Forall (i, p): (all i p)
   Codes of lists of formulas:  Nil: the empty list   Cons (a, l): the list l with a in front *)
structure Logic =
struct
  local
    open BaseLanguage BaseInference Inductive
  in
    val P = Var o v
    val (w, t) = (v "w", v "t")
    val _ = globals := ["w", "t"]
    fun clause name vars prems args : rule = {name = name, vars = vars, prems = prems, args = args}
    fun differ a b = neg (eq a b)
    fun name_in_w x = Cond (mem (v x) w)
    val (p, q, r, l) = (P "p1", P "q1", P "r1", P "l1")

    (* GOAL        x is a formula of Stage00: _|_, (i in j), (p -> q), (all i p). Defined names d(x, y, ...) of the
                   kernel are not modelled.
       MUST FAIL   the empty list is a formula
       CHECKED BY  "(all i ((i in j) -> _|_)) is a formula", "the empty list is no formula" *)
    val Fm : relation = {meta = "Fm", params = [], args = ["x"], rules =
      [clause "falsum" [] [] [Falsum],
       clause "member" ["i1", "j1"] [name_in_w "i1", name_in_w "j1"] [Member (v "i1", v "j1")],
       clause "to" ["p1", "q1"] [Rec [p], Rec [q]] [To (p, q)],
       clause "forall" ["i1", "p1"] [name_in_w "i1", Rec [p]] [Forall (v "i1", p)]]}
    fun formula u = Cond (Meta ("Fm", [code u]))

    (* GOAL        the variable i is not free in the formula x
       INVARIANT   i is not free in (all i p), for every formula p
       MUST FAIL   i is not free in (i in j)
       CHECKED BY  "generalisation over i is impossible with the assumption (i in j)", "... possible ... (j in k)" *)
    fun not_free i u = Meta ("Nf", [i, code u])
    val Nf : relation = {meta = "Nf", params = ["i"], args = ["x"], rules =
      List.map (fn {name, vars, prems, args} => clause name vars (name_in_w "i" :: prems) args)
      [clause "falsum" [] [] [Falsum],
       clause "member" ["i1", "j1"]
         [name_in_w "i1", name_in_w "j1", Cond (differ (v "i1") (v "i")), Cond (differ (v "j1") (v "i"))] [Member (v "i1", v "j1")],
       clause "to" ["p1", "q1"] [formula p, formula q, Rec [p], Rec [q]] [To (p, q)],
       clause "bound" ["p1"] [formula p] [Forall (v "i", p)],
       clause "forall" ["i1", "p1"] [name_in_w "i1", formula p, Rec [p]] [Forall (v "i1", p)]]}

    (* the premises about the parameters j and i, for each clause *)
    fun for_variables rules =
      List.map (fn {name, vars, prems, args} => clause name vars (name_in_w "j" :: name_in_w "i" :: prems) args) rules

    (* GOAL        FFI: the variable j is free for i in the formula x. No free occurrence of i in x is inside (all j ...).
                   The kernel has it as Language.free_for.
       INVARIANT   if i is not free in x, then every j is free for i in x
       MUST FAIL   j is free for i in (all j (i in j))
       CHECKED BY  the theorem not_free_unchanged; "FFI refuses a capture", "FFI allows another quantifier" *)
    val Ff : relation = {meta = "Ff", params = ["j", "i"], args = ["x"], rules = for_variables
      [clause "falsum" [] [] [Falsum],
       clause "member" ["a1", "b1"] [name_in_w "a1", name_in_w "b1"] [Member (v "a1", v "b1")],
       clause "to" ["p1", "q1"] [formula p, formula q, Rec [p], Rec [q]] [To (p, q)],
       clause "absent" ["k1", "p1"] [name_in_w "k1", formula p, Cond (not_free (v "i") (Forall (v "k1", p)))] [Forall (v "k1", p)],
       clause "forall" ["k1", "p1"] [name_in_w "k1", Cond (differ (v "k1") (v "j")), formula p, Rec [p]] [Forall (v "k1", p)]]}

    (* GOAL        y is x[j/i]: x with j for the free occurrences of i. Capture is not excluded here, that is the task
                   of Ff. The kernel has it as Language.substitute.
       INVARIANT   for every formula x and all variables j and i there is exactly one y;
                   if i is not free in x, then y is x
       MUST FAIL   (i in j)[j/i] is (i in j)
       CHECKED BY  the theorems substitution_exists, substitution_unique, not_free_unchanged;
                   "substitution replaces a free variable", "... keeps a bound variable", "... does not exclude a capture" *)
    fun becomes (j, i) a a2 = disj (conj (eq a i) (eq a2 j)) (conj (differ a i) (eq a2 a))     (* a[j/i] is a2 *)
    val Su : relation =
      let val (p2, q2) = (P "p2", P "q2")
          val become = becomes (v "j", v "i")
      in {meta = "Su", params = ["j", "i"], args = ["x", "y"], rules = for_variables
        [clause "falsum" [] [] [Falsum, Falsum],
         clause "member" ["a1", "b1", "a2", "b2"]
           [name_in_w "a1", name_in_w "b1", name_in_w "a2", name_in_w "b2", Cond (become (v "a1") (v "a2")), Cond (become (v "b1") (v "b2"))]
           [Member (v "a1", v "b1"), Member (v "a2", v "b2")],
         clause "to" ["p1", "q1", "p2", "q2"] [formula p, formula q, formula p2, formula q2, Rec [p, p2], Rec [q, q2]] [To (p, q), To (p2, q2)],
         clause "bound" ["p1"] [formula p] [Forall (v "i", p), Forall (v "i", p)],
         clause "forall" ["k1", "p1", "p2"] [name_in_w "k1", Cond (differ (v "k1") (v "i")), formula p, formula p2, Rec [p, p2]]
           [Forall (v "k1", p), Forall (v "k1", p2)]]} end

    (* the axioms: the same in both systems *)
    val axioms =
      [clause "axiom" ["p1"] [formula p, Cond (mem (v "p1") t)] [p],
       clause "weakening" ["p1", "q1"] [formula p, formula q] [To (p, To (q, p))],
       clause "frege" ["p1", "q1", "r1"] [formula p, formula q, formula r]
         [To (To (p, To (q, r)), To (To (p, q), To (p, r)))],
       clause "double_negation" ["p1"] [formula p] [To (Not (Not p), p)],
       (* (all i p) -> p[j/i], if j is free for i in p *)
       clause "instantiation" ["i1", "j1", "p1", "q1"]
         [name_in_w "i1", name_in_w "j1", formula p, formula q, Cond (Meta ("Ff", [v "j1", v "i1", code p])),
          Cond (Meta ("Su", [v "j1", v "i1", code p, code q]))]
         [To (Forall (v "i1", p), q)],
       (* (all i (p -> q)) -> (p -> (all i q)), if i is not free in p *)
       clause "quantified_implication" ["i1", "p1", "q1"]
         [name_in_w "i1", formula p, formula q, Cond (not_free (v "i1") p)]
         [To (Forall (v "i1", To (p, q)), To (p, Forall (v "i1", q)))]]

    (* GOAL        x is provable in Stage00, with the elements of t as further axioms
       INVARIANT   the clauses are the axioms of logic and the rules in Stage00/kernel.ML; only formulas are provable
       CHECKED BY  "((all i (i in j)) -> (j in j)) is provable", "only formulas are provable ...", and the examples for
                   Nf, Ff and Su, which are the conditions of the axioms *)
    val Pr : relation = {meta = "Pr", params = [], args = ["x"], rules = axioms @
      [clause "mp" ["p1", "q1"] [formula p, formula q, Rec [p], Rec [To (p, q)]] [q],
       clause "gen" ["i1", "p1"] [name_in_w "i1", formula p, Rec [p]] [Forall (v "i1", p)]]}

    (* GOAL        l is a finite list of formulas
       MUST FAIL   a formula in the place of the end of the list
       CHECKED BY  "a, b is a list", "a list ends with the empty list, not with a formula" *)
    val Ls : relation = {meta = "Ls", params = [], args = ["l"], rules =
      [clause "nil" [] [] [Nil], clause "cons" ["p1", "l1"] [formula p, Rec [l]] [Cons (p, l)]]}
    fun list u = Cond (Meta ("Ls", [code u]))
    fun occurs_in u l = Meta ("Oc", [code u, code l])
    (* GOAL        the formula x occurs in the list l
       MUST FAIL   a formula occurs in the empty list
       CHECKED BY  "generalisation over i is possible with the assumption (j in k)", which uses the empty list *)
    val Oc : relation = {meta = "Oc", params = [], args = ["x", "l"], rules =
      [clause "here" ["p1", "l1"] [formula p, list l] [p, Cons (p, l)],
       clause "later" ["p1", "q1", "l1"] [formula p, formula q, list l, Rec [p, l]] [p, Cons (q, l)]]}
    fun contained l m = all "x'" (Imp (occurs_in (P "x'") l, occurs_in (P "x'") m))
    fun free_in_none i l = all "x'" (Imp (occurs_in (P "x'") l, not_free i (P "x'")))

    (* GOAL        x is provable from the assumptions in the list l, by the rules in Stage01/kernel.ML
       INVARIANT   if l is empty, then x is provable in Stage00; the order and the repetitions in l do not matter
       MUST FAIL   from p infer (all i p), if i is free in an assumption of this proof
       CHECKED BY  the theorem nothing_new; "generalisation over i is impossible with the assumption (i in j)",
                   "a generalised theorem may be used beside an assumption with the variable" *)
    val Sq : relation = {meta = "Sq", params = [], args = ["l", "x"], rules =
      List.map (fn {name, vars, prems, args} => clause name ("l1" :: vars) (list l :: prems) (l :: args)) (axioms @
      [clause "assumption" ["p1"] [formula p, Cond (occurs_in p l)] [p]]) @
      [clause "mp" ["l1", "p1", "q1"] [list l, formula p, formula q, Rec [l, p], Rec [l, To (p, q)]] [l, q],
       (* the variable must not be free in the assumptions of this proof; others do not matter *)
       clause "gen" ["l1", "i1", "p1"] [list l, name_in_w "i1", formula p, Cond (free_in_none (v "i1") l), Rec [l, p]] [l, Forall (v "i1", p)],
       clause "discharge" ["l1", "p1", "q1"] [list l, formula p, formula q, Rec [Cons (p, l), q]] [l, To (p, q)],
       (* more assumptions, in another order, or repeated *)
       clause "more" ["l1", "m1", "p1"] [list l, list (P "m1"), formula p, Cond (contained l (P "m1")), Rec [l, p]] [P "m1", p]]}

    (* GOAL        the translation: y is (an -> (... -> (a1 -> x))), where l is the list a1, ..., an
       INVARIANT   for every list l of formulas and every formula x there is such a y
       MUST FAIL   the list a before c gives c
       CHECKED BY  the theorem implication_exists; "the list a, b before c means (b -> (a -> c))",
                   "the list a before c does not mean c" *)
    val Im : relation = {meta = "Im", params = [], args = ["l", "x", "y"], rules =
      [clause "nil" ["p1"] [formula p] [Nil, p, p],
       clause "cons" ["p1", "l1", "q1", "r1"] [formula p, list l, formula q, formula r, Rec [l, To (p, q), r]] [Cons (p, l), q, r]]}

    val relations = [Fm, Nf, Ff, Su, Pr, Ls, Oc, Sq, Im]
    val conditions : form list = []
  end
end;
