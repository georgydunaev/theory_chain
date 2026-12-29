(* theory_chain/SetTheory/provable.ML: provable formulas and the deduction theorem for propositional logic (1.1 in
   ../STEPS.txt), proved in Stage04. Load after codes.ML. Untrusted: each step is made by S.

   The same theorem is proved in BASE in ../Stage00/workshop/deduction_propositional. *)
structure ProvableNames =
struct
  local open Terms Symbols CodeNames in
    (* the formulas that are provable from the assumptions in s. f: the class of all formulas. The clauses: an assumption, the
       three axioms of propositional logic in ../Stage00/kernel.ML, modus ponens *)
    fun provable_clauses (f, s) : Clauses.clause list =
      let
        val (p, q, r) = (Variable "p", Variable "q", Variable "r")
        fun formulas ts = case List.rev (List.map (fn t => In (t, f)) ts) of
            last :: rest => List.foldl And last rest | [] => Not False
      in [{variables = ["p"], side = And (In (p, f), In (p, s)), premises = [], result = p},
          {variables = ["p", "q"], side = formulas [p, q], premises = [], result = To (p, To (q, p))},
          {variables = ["p", "q", "r"], side = formulas [p, q, r], premises = [],
           result = To (To (p, To (q, r)), To (To (p, q), To (p, r)))},
          {variables = ["p"], side = formulas [p], premises = [], result = To (Negation (Negation p), p)},
          {variables = ["p", "q"], side = formulas [p, q], premises = [p, To (p, q)], result = q}] end
    local val provable = symbol "provable" ["f", "s"] (Clauses.Least (provable_clauses (Variable "f", Variable "s")))
    in fun Provable (f, s) = provable [f, s] end
  end
end;

functor ProvableFormulas (structure Before : STAGE03 structure S : STAGE04 where type stage03 = Before.theorem
                          val definitions : Kernel.theorem list) :
sig
  (* w, s: only formulas are provable: (all x (x in Provable (Formulas w, s) -> x in Formulas w)) *)
  val only_formulas : S.theorem
  (* w, s, p: if p is a formula, then (p -> p) is provable *)
  val identity : S.theorem
  (* w, s, t, a: if a is a formula, and the elements of t are those of s, and a, then for each x that is provable from t,
     (a -> x) is provable from s *)
  val deduction : S.theorem
  (* w, s, t, a, x: the other direction: if a and x are formulas, each element of s is in t, a is in t, and (a -> x) is provable
     from s, then x is provable from t *)
  val undo : S.theorem
end =
struct
  structure C = Codes (structure Before = Before structure S = S val definitions = definitions)
  structure Tools = Tools (structure Before = Before structure S = S val definitions = definitions)
  structure I = Inductive (structure Before = Before structure S = S val definitions = definitions)
  open Terms S Tools.Rules Tools CodeNames ProvableNames
  fun is p th = Q.replace [] th p
  val v = Variable
  val (w, f, s, t, a, x, p, q, r) = (v "w", v "f", v "s", v "t", v "a", v "x", v "p", v "q", v "r")

  (* what is used about the class f of formulas: _|_ is a formula, and (p -> q) for formulas p and q *)
  val formula_rules = [In (Bottom, f), every ["p", "q"] (chain [In (p, f), In (q, f)] (In (To (p, q), f)))]
  val [bottom_in, to_in] = List.map assume formula_rules
  fun set_of th = N.element_is_set th
  datatype code = V of term | B | T of code * code
  fun term (V t) = t | term B = Bottom | term (T (c, d)) = To (term c, term d)
  (* the code is a formula, by the theorems known about its parts V t *)
  fun formula known c =
    case c of
      V t => by known (In (t, f))
    | B => bottom_in
    | T (c, d) => use (formula known d) (use (formula known c) (values to_in [term c, term d]))

  (* the rules for the class ps of the formulas provable from s; closed: the theorems that it is closed under the clauses *)
  fun logic ps closed known =
    let
      fun rule i cs result premises =
        let val inside = formula known result
        in by (values (List.nth (closed, i)) (List.map term cs) :: set_of inside :: premises @ List.map (formula known) cs) (In (term result, ps)) end
      fun assumption c th = rule 0 [c] c [th]                         (* th: c is in s *)
      fun weakening (c, d) = rule 1 [c, d] (T (c, T (d, c))) []
      fun frege (c, d, e) = rule 2 [c, d, e] (T (T (c, T (d, e)), T (T (c, d), T (c, e)))) []
      fun double_negation c = rule 3 [c] (T (T (T (c, B), B), c)) []
      fun mp (c, d) th th' = rule 4 [c, d] d [th, th']                (* from c and (c -> d): d *)
      (* from d: (c -> d) *)
      fun lifted (c, d) th = mp (d, T (c, d)) th (weakening (d, c))
      (* from (c -> d) and (c -> (d -> e)): (c -> e) *)
      fun mp_under c (d, e) th th' = mp (T (c, d), T (c, e)) th (mp (T (c, T (d, e)), T (T (c, d), T (c, e))) th' (frege (c, d, e)))
      fun identity c = mp_under c (T (c, c), c) (weakening (c, c)) (weakening (c, T (c, c)))
    in {assumption = assumption, weakening = weakening, frege = frege, double_negation = double_negation, mp = mp,
        lifted = lifted, mp_under = mp_under, identity = identity} end

  val (ps, pt) = (v "ps", v "pt")
  val from_s = I.assumed ps (provable_clauses (f, s))
  val from_t = I.assumed pt (provable_clauses (f, t))
  (* the variables and premises of a goal of an induction: proof gets the premises as theorems *)
  fun prove goal proof =
    let
      fun open_goal (Forall (x, p)) = generalisation x (open_goal p)
        | open_goal p = premises p []
      and premises (Implies (h, p)) known = if p = False then finish (Implies (h, p)) known else discharge h (premises p (assume h :: known))
        | premises p known = finish p known
      and finish p known = is p (proof (List.rev known))
    in open_goal goal end

  (* ---- only formulas ---- *)
  val only_formulas_v =
    let
      val goals = #goals from_s ("x", In (x, f))
      val (cp, cq, cr) = (V p, V q, V r)
      fun step (goal, code) = prove goal (fn known => formula known code)
      val codes = [cp, T (cp, T (cq, cp)), T (T (cp, T (cq, cr)), T (T (cp, cq), T (cp, cr))), T (T (T (cp, B), B), cp), cq]
    in #induction from_s ("x", In (x, f)) (List.map step (ListPair.zipEq (goals, codes))) end

  val a_in = assume (In (a, f))
  val cx = V a
  val identity_v = let val h = assume (In (p, f)) in discharge (In (p, f)) (#identity (logic ps (#closed from_s) [h]) (V p)) end

  (* ---- the deduction theorem, by induction over the proof from t ---- *)
  val one_more = Forall ("x", Iff (In (x, t), Or (In (x, s), Equal (x, a))))
  val deduction_v =
    let
      val property = ("x", In (To (a, x), ps))
      val [g0, g1, g2, g3, g4] = #goals from_t property
      val (cp, cq, cr) = (V p, V q, V r)
      fun here known = logic ps (#closed from_s) (a_in :: known)
      val s0 = prove g0 (fn known =>
        let
          val l = here known
          val in_s = In (p, s)
          val goal = In (To (a, p), ps)
          val one = discharge in_s (#lifted l (cx, cp) (#assumption l cp (assume in_s)))
          val e = Equal (p, a)
          val two = discharge e (Q.replace [Q.symmetric (assume e)] (#identity l cx) goal)
        in by (all_elim p (assume one_more) :: one :: two :: known) goal end)
      fun axiom goal code rule = prove goal (fn known => let val l = here known in #lifted l (cx, code) (rule l) end)
      val s1 = axiom g1 (T (cp, T (cq, cp))) (fn l => #weakening l (cp, cq))
      val s2 = axiom g2 (T (T (cp, T (cq, cr)), T (T (cp, cq), T (cp, cr)))) (fn l => #frege l (cp, cq, cr))
      val s3 = axiom g3 (T (T (T (cp, B), B), cp)) (fn l => #double_negation l cp)
      val s4 = prove g4 (fn known =>
        #mp_under (here known) cx (cp, cq) (by known (In (To (a, p), ps))) (by known (In (To (a, To (p, q)), ps))))
    in #induction from_t property [s0, s1, s2, s3, s4] end

  (* ---- the other direction ---- *)
  val more = [Forall ("x", Implies (In (x, s), In (x, t))), In (a, t)]
  val [s_in_t, a_in_t] = List.map assume more
  val weaker =                                             (* what is provable from s is provable from t *)
    let
      val property = ("x", In (x, pt))
      val (cp, cq, cr) = (V p, V q, V r)
      val [g0, g1, g2, g3, g4] = #goals from_s property
      val here = logic pt (#closed from_t)
    in #induction from_s property
         [prove g0 (fn known => #assumption (here known) cp (by (all_elim p s_in_t :: known) (In (p, t)))),
          prove g1 (fn known => #weakening (here known) (cp, cq)), prove g2 (fn known => #frege (here known) (cp, cq, cr)),
          prove g3 (fn known => #double_negation (here known) cp),
          prove g4 (fn known => #mp (here known) (cp, cq) (by known (In (p, pt))) (by known (In (To (p, q), pt))))] end
  val undo_v =
    let
      val h = [In (a, f), In (x, f)] @ more @ [In (To (a, x), ps)]
      val known = List.map assume h
      val l = logic pt (#closed from_t) known
      val th = #mp l (cx, V x) (#assumption l cx a_in_t) (use (List.last known) (values weaker [To (a, x)]))
    in close ["a", "x"] (given h th) end

  (* ---- the classes for the variables ---- *)
  val formula_facts =
    let
      val [bottom, _, to] = C.formulas_closed
      val c = Formulas w
      val at_w = all_elim w to
      val sets = given [In (p, c), In (q, c)] (by [set_of (assume (In (p, c))), set_of (assume (In (q, c))), values (List.nth (C.sets, 2)) [p, q]] (Set (To (p, q))))
      val rule = close ["p", "q"] (given [In (p, c), In (q, c)] (by [values at_w [p, q], sets, assume (In (p, c)), assume (In (q, c))] (In (To (p, q), c))))
    in [by [all_elim w bottom, List.nth (C.sets, 0)] (In (Bottom, c)), rule] end
  val provable_facts = I.defined (Provable (f, s)) (provable_clauses (f, s))
  (* a theorem about the variables f, ps and perhaps pt, for the classes. The theorem is closed for ws at the end *)
  fun for_classes ws th =
    let
      val hyps = formula_rules @ Clauses.hypotheses ps (provable_clauses (f, s)) @ Clauses.hypotheses pt (provable_clauses (f, t))
      val c = Formulas w
      val at_s = List.map (fn th => values (close ["f", "s"] th) [c, s]) provable_facts
      val at_t = List.map (fn th => values (close ["f", "s"] th) [c, t]) provable_facts
      val th = values (close ["f", "ps", "pt"] (given hyps th)) [c, Provable (c, s), Provable (c, t)]
      fun without [] th = th
        | without (h :: hs) th = (case statement th of Implies (p, _) => without hs (use (is p h) th) | _ => raise Fail "for_classes")
    in close ws (without (formula_facts @ at_s @ at_t) th) end
  val only_formulas = for_classes ["w", "s"] only_formulas_v
  val identity = for_classes ["w", "s", "p"] identity_v
  val deduction = for_classes ["w", "s", "t", "a"] (given [In (a, f), one_more] deduction_v)
  val undo = for_classes ["w", "s", "t"] undo_v
end;
