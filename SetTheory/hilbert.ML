(* theory_chain/SetTheory/hilbert.ML: small proofs in the coded logic of propositional formulas, and of formulas with
   quantifiers. Load after codes.ML. Untrusted: each step is made by S. *)
functor Hilbert (structure Before : STAGE03 structure S : STAGE04 where type stage03 = Before.theorem
                 val definitions : Kernel.theorem list) =
struct
  structure Tools = Tools (structure Before = Before structure S = S val definitions = definitions)
  open Terms S Tools.Rules Tools CodeNames
  fun is p th = Q.replace [] th p
  val v = Variable
  val (w, f, i, p, q) = (v "w", v "f", v "i", v "p", v "q")

  (* what is used about the class f of formulas: _|_ is a formula, and (p -> q) for formulas p and q *)
  val formula_rules = [In (Bottom, f), every ["p", "q"] (chain [In (p, f), In (q, f)] (In (To (p, q), f)))]
  val [bottom_in, to_in] = List.map assume formula_rules
  (* only for formulas with quantifiers: (all i p) is a formula, if i is in w, the class of variables, and p is a formula *)
  val all_rule = every ["i", "p"] (chain [In (i, w), In (p, f)] (In (All (i, p), f)))
  val all_in = assume all_rule
  fun set_of th = N.element_is_set th
  datatype code = V of term | B | T of code * code | A of term * code
  fun term (V t) = t | term B = Bottom | term (T (c, d)) = To (term c, term d) | term (A (i, c)) = All (i, term c)
  (* the code is a formula, by the theorems known about its parts V t and about its variables *)
  fun formula known c =
    case c of
      V t => by known (In (t, f))
    | B => bottom_in
    | T (c, d) => use (formula known d) (use (formula known c) (values to_in [term c, term d]))
    | A (i, c) => use (formula known c) (use (by known (In (i, w))) (values all_in [i, term c]))

  (* the rules for the class ps of the formulas provable from s; closed: the theorems that it is closed under the clauses. The
     first five clauses are those of provable_clauses in provable.ML. "rule" is for the other clauses: its number, its variables,
     the code of the result, and the premises that are no formulas *)
  fun logic ps closed known =
    logic_with (fn i => fn ts => fn result => fn premises =>
      by (values (List.nth (closed, i)) ts :: set_of (formula known result) :: premises) (In (term result, ps))) known
  (* the same for any other class of formulas, or of pairs of a list and a formula, that has these rules *)
  and logic_with rule' known =
    let
      fun rule i cs result premises = rule' i (List.map term cs) result (premises @ List.map (formula known) cs)
      fun assumption c th = rule 0 [c] c [th]                         (* th: c is in s *)
      fun weakening (c, d) = rule 1 [c, d] (T (c, T (d, c))) []
      fun frege (c, d, e) = rule 2 [c, d, e] (T (T (c, T (d, e)), T (T (c, d), T (c, e)))) []
      fun double_negation c = rule 3 [c] (T (T (T (c, B), B), c)) []
      fun mp (c, d) th th' = rule 4 [c, d] d [th, th']                (* from c and (c -> d): d *)
      (* from d: (c -> d) *)
      fun lifted (c, d) th = mp (d, T (c, d)) th (weakening (d, c))
      (* from (c -> d) and (c -> (d -> e)): (c -> e) *)
      fun mp_under c (d, e) th th' = mp (T (c, d), T (c, e)) th (mp (T (c, T (d, e)), T (T (c, d), T (c, e))) th' (frege (c, d, e)))
      (* from (c -> d) and (d -> e): (c -> e) *)
      fun follow (c, d, e) th th' = mp_under c (d, e) th (lifted (c, T (d, e)) th')
      (* from (c' -> c) and (d -> d'): ((c -> d) -> (c' -> d')) *)
      fun composed (c, d) (c', d') th th' =
        let
          val all = T (c, d)
          val one = follow (all, T (c', all), T (T (c', c), T (c', d))) (weakening (all, c')) (frege (c', c, d))
          val two = mp_under all (T (c', c), T (c', d)) (lifted (all, T (c', c)) th) one
          val three = mp (T (c', T (d, d')), T (T (c', d), T (c', d'))) (lifted (c', T (d, d')) th') (frege (c', d, d'))
        in follow (all, T (c', d), T (c', d')) two three end
      fun identity c = mp_under c (T (c, c), c) (weakening (c, c)) (weakening (c, T (c, c)))
      (* (c and d) is the formula (not (c -> (not d))). From it: c, and d. From both: it *)
      fun negation c = T (c, B)
      fun halves (c, d) th =
        let
          val inside = T (c, negation d)
          fun proved e th' = mp (negation (negation e), e) (follow (negation e, inside, B) th' th) (double_negation e)
        in (proved c (composed (c, B) (c, negation d) (identity c) (weakening (B, d))), proved d (weakening (negation d, c))) end
      fun both (c, d) th th' =
        let val h = T (c, negation d)
        in mp_under h (d, B) (lifted (h, d) th') (mp_under h (c, negation d) (lifted (h, c) th) (identity h)) end
    in {rule = rule', assumption = assumption, weakening = weakening, frege = frege, double_negation = double_negation, mp = mp,
        lifted = lifted, mp_under = mp_under, follow = follow, composed = composed, halves = halves, both = both, identity = identity} end

  (* the variables and premises of a goal of an induction: proof gets the premises as theorems *)
  fun prove goal proof =
    let
      fun open_goal (Forall (x, p)) = generalisation x (open_goal p)
        | open_goal p = premises p []
      and premises (Implies (h, p)) known = if p = False then finish (Implies (h, p)) known else discharge h (premises p (assume h :: known))
        | premises p known = finish p known
      and finish p known = is p (proof (List.rev known))
    in open_goal goal end
end;
