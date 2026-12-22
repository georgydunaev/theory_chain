(* theory_chain/Stage00/workshop/connectives/logic.ML: the coded logic of the first theorem, as lists of clauses.
   Load after inductive.ML. These definitions are what the theorem is about: read them first.

   Syntax and codes must not be confused. A formula is syntax. BASE speaks about classes, so each formula is
   modelled by a set, its code; w is the class of the codes of the propositional letters. The relations
   below hold between codes. Each is the least one that satisfies its clauses.
   Codes:  Falsum: _|_   Atom i: a letter   To (p, q): (p -> q)
           Truth: true   Neg p: (not p)   Con (p, q): (p and q)   Dis (p, q): (p or q)
   Not p is only short for To (p, Falsum). *)
structure Logic =
struct
  local
    open BaseLanguage BaseInference Inductive
  in
    val P = Var o v
    val w = v "w"
    val _ = globals := ["w"]
    fun is m u = Cond (Meta (m, [code u]))
    val letter = Cond (mem (v "i1") w)

    (* the formulas that replace (p and q) and (p or q) *)
    fun And (p, q) = Not (To (p, Not q))
    fun Or (p, q) = To (Not p, q)

    fun clause name vars prems args : rule = {name = name, vars = vars, prems = prems, args = args}
    (* codes of formulas: Fm with all connectives, Gm with _|_ and -> only *)
    val (p, q, r, p2, q2) = (P "p1", P "q1", P "r1", P "p2", P "q2")
    val both = [Rec [p], Rec [q]]
    val basic = [clause "falsum" [] [] [Falsum], clause "atom" ["i1"] [letter] [Atom (v "i1")],
                 clause "to" ["p1", "q1"] both [To (p, q)]]
    val defined = [clause "truth" [] [] [Truth], clause "neg" ["p1"] [Rec [p]] [Neg p],
                   clause "con" ["p1", "q1"] both [Con (p, q)], clause "dis" ["p1", "q1"] both [Dis (p, q)]]
    val Fm : relation = {meta = "Fm", params = [], args = ["x"], rules = basic @ defined}
    val Gm : relation = {meta = "Gm", params = [], args = ["x"], rules = basic}

    (* models "y is x with every defined connective rewritten by its definition" *)
    val Tr : relation =
      let
        fun one name a b = clause name ["p1", "p2"] [is "Fm" p, is "Gm" p2, Rec [p, p2]] [a, b]
        fun two name a b = clause name ["p1", "q1", "p2", "q2"]
          [is "Fm" p, is "Fm" q, is "Gm" p2, is "Gm" q2, Rec [p, p2], Rec [q, q2]] [a, b]
      in
        {meta = "Tr", params = [], args = ["x", "y"], rules =
          [clause "falsum" [] [] [Falsum, Falsum],
           clause "atom" ["i1"] [letter] [Atom (v "i1"), Atom (v "i1")],
           two "to" (To (p, q)) (To (p2, q2)),
           clause "truth" [] [] [Truth, Not Falsum],
           one "neg" (Neg p) (Not p2),
           two "con" (Con (p, q)) (And (p2, q2)),
           two "dis" (Dis (p, q)) (Or (p2, q2))]}
      end

    (* codes of provable formulas: three axioms, more axioms, modus ponens *)
    fun provable_relation meta fm more : relation =
      {meta = meta, params = [], args = ["x"], rules =
        [clause "weakening" ["p1", "q1"] [is fm p, is fm q] [To (p, To (q, p))],
         clause "frege" ["p1", "q1", "r1"] [is fm p, is fm q, is fm r] [To (To (p, To (q, r)), To (To (p, q), To (p, r)))],
         clause "double_negation" ["p1"] [is fm p] [To (Not (Not p), p)],
         clause "mp" ["p1", "q1"] [is fm p, is fm q, Rec [p], Rec [To (p, q)]] [q]] @ more}
    (* the axioms that define the connectives: each formula implies its definition, and is implied by it *)
    val definitions =
      let fun both name vars prems a b = [clause (name ^ "_1") vars prems [To (a, b)], clause (name ^ "_2") vars prems [To (b, a)]]
          val (one, two) = ([is "Fm" p], [is "Fm" p, is "Fm" q])
      in both "truth" [] [] Truth (Not Falsum) @ both "neg" ["p1"] one (Neg p) (Not p) @
         both "con" ["p1", "q1"] two (Con (p, q)) (And (p, q)) @ both "dis" ["p1", "q1"] two (Dis (p, q)) (Or (p, q)) end
    val Pe = provable_relation "Pe" "Fm" definitions       (* with the defined connectives *)
    val Pm = provable_relation "Pm" "Gm" []                (* with _|_ and -> only *)

    val relations = [Fm, Gm, Tr, Pe, Pm]
    val conditions : form list = []
  end
end;
