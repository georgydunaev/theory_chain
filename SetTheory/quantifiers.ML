(* theory_chain/SetTheory/quantifiers.ML: the coded logic with quantifiers, and its deduction theorem, proved in Stage04. Load
   after hilbert.ML and provable.ML. Untrusted: each step is made by S.

   The definitions are those of ../Stage00/workshop/deduction/logic.ML, whose comments say what each relation models and when it
   must fail. w is the class of the codes of variables. A relation is a class of pairs, (i, x) or (j, (i, x)) and so on. *)
structure QuantifierNames =
struct
  local
    open Terms Names Symbols CodeNames
    val v = Variable
    val (i, j, k, p, q, r) = (v "i", v "j", v "k", v "p", v "q", v "r")
    val (a, b, p', q') = (v "a", v "b", v "p'", v "q'")
    fun all_of ps = case List.rev ps of last :: rest => List.foldl And last rest | [] => Not False
    fun clause xs side premises result : Clauses.clause = {variables = xs, side = all_of side, premises = premises, result = result}
    fun ins c ts = List.map (fn t => In (t, c)) ts
    fun differ (s, t) = Not (Equal (s, t))
  in
    (* the pair of Names, but with fixed names for its bound variables: so terms can be put into it in any order *)
    local val pair = symbol "pair" ["s", "t"] (Ordered (v "s", v "t"))
    in fun Ordered (s, t) = pair [s, t] end
    fun Triple (s, t, r) = Ordered (s, Ordered (t, r))
    fun Quadruple (s, t, r, u) = Ordered (s, Triple (t, r, u))

    (* the formulas of Stage00, without defined names *)
    fun formula_clauses w =
      [clause [] [] [] Bottom, clause ["i", "j"] (ins w [i, j]) [] (Member (i, j)),
       clause ["p", "q"] [] [p, q] (To (p, q)), clause ["i", "p"] (ins w [i]) [p] (All (i, p))]
    (* (i, x): the variable i is not free in the formula x. f: the class of formulas *)
    fun not_free_clauses (w, f) =
      [clause ["i"] (ins w [i]) [] (Ordered (i, Bottom)),
       clause ["i", "j", "k"] (ins w [i, j, k] @ [differ (j, i), differ (k, i)]) [] (Ordered (i, Member (j, k))),
       clause ["i", "p", "q"] (ins w [i] @ ins f [p, q]) [Ordered (i, p), Ordered (i, q)] (Ordered (i, To (p, q))),
       clause ["i", "p"] (ins w [i] @ ins f [p]) [] (Ordered (i, All (i, p))),
       clause ["i", "j", "p"] (ins w [i, j] @ ins f [p]) [Ordered (i, p)] (Ordered (i, All (j, p)))]
    (* (j, (i, x)): the variable j is free for i in x. nf: the class of the relation "not free" *)
    fun free_for_clauses (w, f, nf) =
      [clause ["j", "i"] (ins w [j, i]) [] (Triple (j, i, Bottom)),
       clause ["j", "i", "a", "b"] (ins w [j, i, a, b]) [] (Triple (j, i, Member (a, b))),
       clause ["j", "i", "p", "q"] (ins w [j, i] @ ins f [p, q]) [Triple (j, i, p), Triple (j, i, q)] (Triple (j, i, To (p, q))),
       clause ["j", "i", "k", "p"] (ins w [j, i, k] @ ins f [p] @ [In (Ordered (i, All (k, p)), nf)]) [] (Triple (j, i, All (k, p))),
       clause ["j", "i", "k", "p"] (ins w [j, i, k] @ ins f [p] @ [differ (k, j)]) [Triple (j, i, p)] (Triple (j, i, All (k, p)))]
    (* (j, (i, (x, y))): y is x[j/i] *)
    fun substitution_clauses (w, f) =
      let fun becomes (s, t) = Or (And (Equal (s, i), Equal (t, j)), And (differ (s, i), Equal (t, s)))              (* s[j/i] is t *)
          val (a', b') = (v "a'", v "b'")
      in [clause ["j", "i"] (ins w [j, i]) [] (Quadruple (j, i, Bottom, Bottom)),
          clause ["j", "i", "a", "b", "a'", "b'"] (ins w [j, i, a, b, a', b'] @ [becomes (a, a'), becomes (b, b')]) []
            (Quadruple (j, i, Member (a, b), Member (a', b'))),
          clause ["j", "i", "p", "q", "p'", "q'"] (ins w [j, i] @ ins f [p, q, p', q']) [Quadruple (j, i, p, p'), Quadruple (j, i, q, q')]
            (Quadruple (j, i, To (p, q), To (p', q'))),
          clause ["j", "i", "p"] (ins w [j, i] @ ins f [p]) [] (Quadruple (j, i, All (i, p), All (i, p))),
          clause ["j", "i", "k", "p", "p'"] (ins w [j, i, k] @ ins f [p, p'] @ [differ (k, i)]) [Quadruple (j, i, p, p')]
            (Quadruple (j, i, All (k, p), All (k, p')))] end
    (* the formulas that are provable from the assumptions in s, if only variables from the class g are generalised. In Stage00, s
       is the class of the axioms of set theory, and g is w *)
    fun proof_clauses (w, f, nf, ff, su) (s, g) =
      ProvableNames.provable_clauses (f, s) @
      [clause ["i", "j", "p", "q"] (ins w [i, j] @ ins f [p, q] @ [In (Triple (j, i, p), ff), In (Quadruple (j, i, p, q), su)]) []
         (To (All (i, p), q)),
       clause ["i", "p", "q"] (ins w [i] @ ins f [p, q] @ [In (Ordered (i, p), nf)]) [] (To (All (i, To (p, q)), To (p, All (i, q)))),
       clause ["i", "p"] (ins w [i] @ ins g [i] @ ins f [p]) [p] (All (i, p))]

    local
      val (w, f, nf, ff, su, s, g) = (v "w", v "f", v "nf", v "ff", v "su", v "s", v "g")
      val formulas = symbol "qformulas" ["w"] (Clauses.Least (formula_clauses w))
      val not_free = symbol "notfree" ["w", "f"] (Clauses.Least (not_free_clauses (w, f)))
      val free_for = symbol "freefor" ["w", "f", "nf"] (Clauses.Least (free_for_clauses (w, f, nf)))
      val substitution = symbol "substitution" ["w", "f"] (Clauses.Least (substitution_clauses (w, f)))
      val proofs = symbol "proofs" ["w", "f", "nf", "ff", "su", "s", "g"] (Clauses.Least (proof_clauses (w, f, nf, ff, su) (s, g)))
    in
      fun QFormulas w = formulas [w]
      fun NotFreeIn (w, f) = not_free [w, f]
      fun FreeFor (w, f, nf) = free_for [w, f, nf]
      fun Substitution (w, f) = substitution [w, f]
      fun Proofs (w, f, nf, ff, su) (s, g) = proofs [w, f, nf, ff, su, s, g]
    end
    fun NotFree w = NotFreeIn (w, QFormulas w)
    (* the logic of Stage00 *)
    fun Theorems w = let val f = QFormulas w in Proofs (w, f, NotFree w, FreeFor (w, f, NotFree w), Substitution (w, f)) end
  end
end;

functor Quantifiers (structure Before : STAGE03 structure S : STAGE04 where type stage03 = Before.theorem
                     val definitions : Kernel.theorem list) :
sig
  (* w, s, g: only formulas are provable *)
  val only_formulas : S.theorem
  (* w, s, t, g, h, a: the deduction theorem. Let a be a formula, let the elements of t be those of s, and a, and let each variable
     in h be in g and not be free in a. If x is provable from t, and only variables from h are generalised, then (a -> x) is
     provable from s, and only variables from g are generalised *)
  val deduction : S.theorem
  (* w: the class of formulas has the three rules formula_rules and all_rule of hilbert.ML *)
  val formula_facts : S.theorem list
end =
struct
  structure H = Hilbert (structure Before = Before structure S = S val definitions = definitions)
  structure C = Codes (structure Before = Before structure S = S val definitions = definitions)
  structure I = Inductive (structure Before = Before structure S = S val definitions = definitions)
  open Terms S Names H QuantifierNames
  val (nf, ff, su, s, t, g, h, a, x, r, j) = (v "nf", v "ff", v "su", v "s", v "t", v "g", v "h", v "a", v "x", v "r", v "j")
  val (ps, pt) = (v "ps", v "pt")
  val base = (w, f, nf, ff, su)
  val from_s = I.assumed ps (proof_clauses base (s, g))
  val from_t = I.assumed pt (proof_clauses base (t, h))
  val (cp, cq, cr) = (V p, V q, V r)
  (* the results of the clauses *)
  val codes = [cp, T (cp, T (cq, cp)), T (T (cp, T (cq, cr)), T (T (cp, cq), T (cp, cr))), T (T (T (cp, B), B), cp), cq,
    T (A (i, cp), cq), T (A (i, T (cp, cq)), T (cp, A (i, cq))), A (i, cp)]
  val only_formulas_v = #induction from_s ("x", In (x, f)) (List.map (fn (goal, code) => prove goal (fn known => formula known code))
    (ListPair.zipEq (#goals from_s ("x", In (x, f)), codes)))

  (* ---- the deduction theorem, by induction over the proof from t ---- *)
  val a_in = assume (In (a, f))
  val cx = V a
  val one_more = Forall ("x", Iff (In (x, t), Or (In (x, s), Equal (x, a))))
  val fewer = Forall ("i", Implies (In (i, h), And (In (i, g), In (Ordered (i, a), nf))))
  val deduction_v =
    let
      val property = ("x", In (To (a, x), ps))
      val goals = #goals from_t property
      fun here known = logic ps (#closed from_s) (a_in :: known)
      fun step 0 known =
            let
              val l = here known
              val goal = In (To (a, p), ps)
              val one = discharge (In (p, s)) (#lifted l (cx, cp) (#assumption l cp (assume (In (p, s)))))
              val e = Equal (p, a)
              val two = discharge e (Q.replace [Q.symmetric (assume e)] (#identity l cx) goal)
            in by (all_elim p (assume one_more) :: one :: two :: known) goal end
        | step 4 known = #mp_under (here known) cx (cp, cq) (by known (In (To (a, p), ps))) (by known (In (To (a, To (p, q)), ps)))
        | step 7 known =
            let
              val l = here known
              val inside = by (all_elim i (assume fewer) :: known) (And (In (i, g), In (Ordered (i, a), nf)))
              val all = known @ [inside, a_in, formula (a_in :: known) (T (cx, cp))]
              val general = #rule l 7 [i, To (a, p)] (A (i, T (cx, cp))) (by known (In (To (a, p), ps)) :: all)
              val moved = #rule l 6 [i, a, p] (T (A (i, T (cx, cp)), T (cx, A (i, cp)))) all
            in #mp l (A (i, T (cx, cp)), T (cx, A (i, cp))) general moved end
        | step n known =                                   (* an axiom, with all its variables *)
            let val l = here known
                val code = List.nth (codes, n)
            in #lifted l (cx, code) (#rule l n (List.map v (variables_before (List.nth (goals, n)))) code known) end
      and variables_before (Forall (x, p)) = x :: variables_before p
        | variables_before _ = []
    in #induction from_t property (List.tabulate (List.length goals, fn n => prove (List.nth (goals, n)) (step n))) end

  (* ---- the classes for the variables ---- *)
  val formula_facts =
    let
      val c = QFormulas w
      val [bottom, _, to, all, _] = I.defined c (formula_clauses w)
      val both = [assume (In (p, c)), assume (In (q, c))]
      val to_set = by (values (List.nth (C.sets, 2)) [p, q] :: List.map set_of both) (Set (To (p, q)))
      val one = [assume (In (i, w)), assume (In (p, c))]
      val all_set = by (values (List.nth (C.sets, 4)) [i, p] :: List.map set_of one) (Set (All (i, p)))
    in [by [bottom, List.nth (C.sets, 0)] (In (Bottom, c)),
        close ["p", "q"] (given [In (p, c), In (q, c)] (by (values to [p, q] :: to_set :: both) (In (To (p, q), c)))),
        close ["i", "p"] (given [In (i, w), In (p, c)] (by (values all [i, p] :: all_set :: one) (In (All (i, p), c))))] end
  val proof_facts = I.defined (Proofs base (s, g)) (proof_clauses base (s, g))
  fun for_classes ws th =
    let
      val hyps = formula_rules @ [all_rule] @ Clauses.hypotheses ps (proof_clauses base (s, g)) @ Clauses.hypotheses pt (proof_clauses base (t, h))
      val names = ["f", "nf", "ff", "su"]
      val c = QFormulas w
      val classes = [c, NotFree w, FreeFor (w, c, NotFree w), Substitution (w, c)]
      fun facts (s, g) = List.map (fn th => values (close (names @ ["s", "g"]) th) (classes @ [s, g])) proof_facts
      val th = values (close (names @ ["ps", "pt"]) (given hyps th)) (classes @ [Theorems w (s, g), Theorems w (t, h)])
      fun without [] th = th
        | without (h :: hs) th = (case statement th of Implies (p, _) => without hs (use (is p h) th) | _ => raise Fail "for_classes")
    in close ws (without (formula_facts @ facts (s, g) @ facts (t, h)) th) end
  val only_formulas = for_classes ["w", "s", "g"] only_formulas_v
  val deduction = for_classes ["w", "s", "t", "g", "h", "a"] (given [In (a, f), one_more, fewer] deduction_v)
  val formula_facts = List.map (generalisation "w") formula_facts
end;
