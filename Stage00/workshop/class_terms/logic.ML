(* theory_chain/Stage00/workshop/class_terms/logic.ML: the coded logic of Stage04, class terms {i | p}. Load after
   ../equality/logic.ML and ../equality/proof.ML. The relations before this file describe Stage03; those here describe
   Stage04 and the translation. The comments in ../deduction/logic.ML explain the codes and the words GOAL, INVARIANT,
   MUST FAIL.

   The fixed names:  w: the variables of Stage03    u: the variables of Stage04, a part of w
                     n0, n1, n2, n3: four variables of Stage03 that are not in u, for the translation
   An expression is a formula or a term. Its kind is the code F or T. The code of a variable, as a term, is the variable. *)
structure Logic =
struct
  open Logic
  local
    open BaseLanguage BaseInference Inductive
    val P = Var o v
    (* each clause says first that its parameters are sets: only sets have codes *)
    fun clause name vars prems args : rule =
      {name = name, vars = vars, prems = List.map (fn x => Cond (set (v x))) vars @ prems, args = args}
  in
    val _ = globals := ["w", "t", "u", "n0", "n1", "n2", "n3"]
    fun with_premises more ({name, vars, prems, args} : rule) : rule = {name = name, vars = vars, prems = more @ prems, args = args}
    val u = v "u"
    val (n0, n1, n2, n3) = (v "n0", v "n1", v "n2", v "n3")
    val (F, T) = (Falsum, Nil)
    val (p, q, r, l, p2, q2, m) = (P "p1", P "q1", P "r1", P "l1", P "p2", P "q2", P "m1")
    val (i, k, a, b, a2, b2) = (v "i1", v "k1", v "a1", v "b1", v "a2", v "b2")
    fun user x = Cond (mem x u)

    (* GOAL        x is an expression of the kind k: a formula, F, or a term, T. An atom is (s in t), for terms s and t;
                   a term is a variable or {i | p}
       MUST FAIL   {i | (i in i)} is a formula
       CHECKED BY  "{i | not (i in i)} is a term", "a class term is no formula" *)
    fun is_a kind x = Meta ("Ex", [code kind, code x])
    val Ex : relation = {meta = "Ex", params = [], args = ["k", "x"], rules =
      [clause "falsum" [] [] [F, Falsum],
       clause "member" ["a1", "b1"] [Rec [T, Var a], Rec [T, Var b]] [F, Member (a, b)],
       clause "to" ["p1", "q1"] [Rec [F, p], Rec [F, q]] [F, To (p, q)],
       clause "forall" ["i1", "p1"] [user i, Rec [F, p]] [F, Forall (i, p)],
       clause "variable" ["i1"] [user i] [T, Var i],
       clause "class" ["i1", "p1"] [user i, Rec [F, p]] [T, Abstract (i, p)]]}
    fun formula4 x = Cond (is_a F x)

    (* GOAL        the variable i is not free in the expression x. In {i | p} it is bound
       MUST FAIL   i is not free in {j | (i in j)}
       CHECKED BY  "i is free in {j | (i in j)}", "i is not free in {i | (i in i)}" *)
    fun absent i kind x = Meta ("Nx", [i, code kind, code x])
    val Nx : relation =
      let val i' = v "i" in {meta = "Nx", params = ["i"], args = ["k", "x"], rules =
      List.map (with_premises [user i'])
      [clause "falsum" [] [] [F, Falsum],
       clause "member" ["a1", "b1"] [Rec [T, Var a], Rec [T, Var b]] [F, Member (a, b)],
       clause "to" ["p1", "q1"] [Rec [F, p], Rec [F, q]] [F, To (p, q)],
       clause "bound" ["p1"] [formula4 p] [F, Forall (i', p)],
       clause "forall" ["i1", "p1"] [user i, Rec [F, p]] [F, Forall (i, p)],
       clause "variable" ["i1"] [user i, Cond (differ i i')] [T, Var i],
       clause "bound_class" ["p1"] [formula4 p] [T, Abstract (i', p)],
       clause "class" ["i1", "p1"] [user i, Rec [F, p]] [T, Abstract (i, p)]]} end

    (* GOAL        y is x[s/i], and the term s is free for i in x: no free i in x is inside a quantifier or a class term
                   that binds a free variable of s. The kernel of Stage03 has these as two functions
       MUST FAIL   the substitution of s for i in (all j ...), if j is free in s and i is free there
       CHECKED BY  "a class term for i", "a variable of the term would be captured" *)
    fun put s i kind x y = Meta ("Sx", [s, i, code kind, code x, code y])
    val Sx : relation =
      let val (s, i') = (v "s", v "i") in {meta = "Sx", params = ["s", "i"], args = ["k", "x", "y"], rules =
      List.map (with_premises [Cond (is_a T (Var s)), user i'])
      [clause "absent" ["k1", "p1"] [Cond (absent i' (Var k) p)] [Var k, p, p],
       clause "here" [] [] [T, Var i', Var s],
       clause "member" ["a1", "b1", "a2", "b2"] [Rec [T, Var a, Var a2], Rec [T, Var b, Var b2]] [F, Member (a, b), Member (a2, b2)],
       clause "to" ["p1", "q1", "p2", "q2"] [Rec [F, p, p2], Rec [F, q, q2]] [F, To (p, q), To (p2, q2)],
       clause "forall" ["i1", "p1", "p2"] [user i, Cond (differ i i'), Cond (absent i T (Var s)), Rec [F, p, p2]]
         [F, Forall (i, p), Forall (i, p2)],
       clause "class" ["i1", "p1", "p2"] [user i, Cond (differ i i'), Cond (absent i T (Var s)), Rec [F, p, p2]]
         [T, Abstract (i, p), Abstract (i, p2)]]} end

    (* formulas of Stage03 *)
    fun And (p, q) = Not (To (p, Not q))
    fun some i p = Not (Forall (i, Not p))
    fun is_set k i = some k (Member (i, k))                                      (* the variable i is a set *)
    fun is_class k (n, i, p) = Forall (i, both_ways (Member (i, n), And (is_set k i, p)))       (* the class n is {i | p} *)

    (* GOAL        the translation. For a formula x: y is x without class terms, and n is n1 (it says nothing).
                   For a term x: y says "the class n is x"
       INVARIANT   every formula has exactly one translation. A formula without class terms is equivalent to its translation:
                   the translation of (i in j) is "there is n1 = i, and there is n2 = j, and (n1 in n2)"
       CHECKED BY  the theorems translation_exists, translation_unique, old_formulas *)
    fun new_name n = conj (mem n w) (conj (neg (mem n u)) (differ n n0))
    fun translated_atom p q = some n1 (And (p, some n2 (And (q, Member (n1, n2)))))
    fun translates kind n x y = Meta ("Tx", [code kind, n, code x, code y])
    val Tx : relation = {meta = "Tx", params = [], args = ["k", "n", "x", "y"], rules =
      List.map (with_premises (List.map (fn n => Cond (mem n w)) [n0, n1, n2]))
      [clause "falsum" [] [] [F, Var n1, Falsum, Falsum],
       clause "member" ["a1", "b1", "p1", "q1"] [Rec [T, Var n1, Var a, p], Rec [T, Var n2, Var b, q]] [F, Var n1, Member (a, b), translated_atom p q],
       clause "to" ["p1", "q1", "p2", "q2"] [Rec [F, Var n1, p, p2], Rec [F, Var n1, q, q2]] [F, Var n1, To (p, q), To (p2, q2)],
       clause "forall" ["i1", "p1", "p2"] [user i, Rec [F, Var n1, p, p2]] [F, Var n1, Forall (i, p), Forall (i, p2)],
       clause "variable" ["m1", "i1"] [Cond (new_name (v "m1")), user i] [T, m, Var i, same n0 (v "m1", i)],
       clause "class" ["m1", "i1", "p1", "p2"] [Cond (new_name (v "m1")), user i, Rec [F, Var n1, p, p2]]
         [T, m, Abstract (i, p), is_class n0 (v "m1", i, p2)]]}

    (* GOAL        x is a formula of Stage03 with variables in u: a formula of Stage04 without class terms *)
    val Ol : relation = {meta = "Ol", params = [], args = ["x"], rules =
      [clause "falsum" [] [] [Falsum], clause "member" ["i1", "k1"] [user i, user k] [Member (i, k)],
       clause "to" ["p1", "q1"] [Rec [p], Rec [q]] [To (p, q)], clause "forall" ["i1", "p1"] [user i, Rec [p]] [Forall (i, p)]]}
    fun old x = Meta ("Ol", [code x])

    (* GOAL        lists of formulas of Stage04; the formula x occurs in the list l; m has the translations of the formulas in l *)
    val Lx : relation = {meta = "Lx", params = [], args = ["l"], rules =
      [clause "nil" [] [] [Nil], clause "cons" ["p1", "l1"] [formula4 p, Rec [l]] [Cons (p, l)]]}
    fun is_list4 l = Meta ("Lx", [code l])
    fun occurs4 x l = Meta ("Ox", [code x, code l])
    val Ox : relation = {meta = "Ox", params = [], args = ["x", "l"], rules =
      [clause "here" ["p1", "l1"] [formula4 p, Cond (is_list4 l)] [p, Cons (p, l)],
       clause "later" ["p1", "q1", "l1"] [formula4 q, Rec [p, l]] [p, Cons (q, l)]]}
    fun list_translates l m = Meta ("Tl", [code l, code m])
    val Tl : relation = {meta = "Tl", params = [], args = ["l", "m"], rules =
      [clause "nil" [] [] [Nil, Nil],
       clause "cons" ["p1", "p2", "l1", "m1"] [Cond (translates F n1 p p2), Rec [l, m]] [Cons (p, l), Cons (p2, m)]]}
    fun contained4 l m = all "x'" (Imp (occurs4 (P "x'") l, occurs4 (P "x'") m))
    fun absent_in_list i l = all "x'" (Imp (occurs4 (P "x'") l, absent i F (P "x'")))

    (* GOAL        x is provable from the assumptions in the list l in Stage04: the rules of Stage01 for formulas with class terms,
                   instantiation with a term, the theorems of Stage03, and (i in {i | p}) iff (i is a set and p)
       MUST FAIL   from (i in j) infer (all i (i in j)), if (i in j) is an assumption
       CHECKED BY  the theorems stage04_to_stage03, nothing_new *)
    val Qx : relation = {meta = "Qx", params = [], args = ["l", "x"], rules =
      List.map (fn {name, vars, prems, args} => {name = name, vars = "l1" :: vars, prems = Cond (is_list4 l) :: prems, args = l :: args})
      [clause "stage03" ["p1"] [Cond (old p), Cond (Meta ("Sl", [code Nil, code p]))] [p],
       clause "weakening" ["p1", "q1"] [formula4 p, formula4 q] [To (p, To (q, p))],
       clause "frege" ["p1", "q1", "r1"] [formula4 p, formula4 q, formula4 r] [To (To (p, To (q, r)), To (To (p, q), To (p, r)))],
       clause "double_negation" ["p1"] [formula4 p] [To (Not (Not p), p)],
       clause "instantiation" ["a1", "i1", "p1", "q1"] [Cond (put a i F p q)] [To (Forall (i, p), q)],
       clause "quantified_implication" ["i1", "p1", "q1"] [user i, formula4 q, Cond (absent i F p)] [To (Forall (i, To (p, q)), To (p, Forall (i, q)))],
       clause "class_term" ["i1", "k1", "p1"] [user i, user k, Cond (differ k i), formula4 p]
         [both_ways (atom (Var i, Abstract (i, p)), And (is_set k i, p))],
       clause "assumption" ["p1"] [Cond (occurs4 p l)] [p]] @
      [clause "mp" ["l1", "p1", "q1"] [Rec [l, p], Rec [l, To (p, q)]] [l, q],
       clause "gen" ["l1", "i1", "p1"] [user i, Cond (absent_in_list i l), Rec [l, p]] [l, Forall (i, p)],
       clause "discharge" ["l1", "p1", "q1"] [formula4 p, Rec [Cons (p, l), q]] [l, To (p, q)],
       clause "more" ["l1", "m1", "p1"] [Cond (is_list4 m), Cond (contained4 l m), Rec [l, p]] [m, p]]}

    (* ---- what the theorems assume about the fixed names, and about t ---- *)
    val variables_of_stage03 = all "x'" (Imp (mem (v "x'") u, mem (v "x'") w))
    val four = [n0, n1, n2, n3]
    val reserved = conjs (List.map (fn n => mem n w) four @ List.map (fn n => neg (mem n u)) four @
      List.concat (List.map (fn n => List.mapPartial (fn m => if n = m then NONE else SOME (differ n m)) four) four))
    (* no variable is the code of a class term. So a term is a variable or a class term, not both *)
    val no_class_is_a_variable = alls ["i'", "p'"] (imps [mem (v "i'") u, is_a F (P "p'")] (neg (mem (code (Abstract (v "i'", P "p'"))) u)))
    (* the scheme of comprehension, for all variables: Stage01 proves "there is a class n that is {i | p}" *)
    val comprehension = alls ["n'", "i'", "k'", "p'"]
      (let val (n, i, k, p) = (v "n'", v "i'", v "k'", P "p'")
       in imps [mem n w, mem i w, mem k w, differ n i, differ k i, Meta ("Fm", [code p]), not_free n p]
            (Meta ("Sq", [code Nil, code (some n (is_class k (n, i, p)))])) end)
    val conditions = conditions @ [variables_of_stage03, reserved, no_class_is_a_variable, comprehension]

    val relations = relations @ [Ex, Nx, Sx, Tx, Ol, Lx, Ox, Tl, Qx]
  end
end;
