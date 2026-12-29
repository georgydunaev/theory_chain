(* theory_chain/SetTheory/replacement.ML: the theorem that justifies Stage02 (2.5 in ../STEPS.txt), proved in Stage04. Load after
   natural.ML. Untrusted: each step is made by S.

   The definitions are those of ../Stage00/workshop/replacement/logic.ML. The proof on paper is in ../Stage02/THEOREM.md. *)
structure ReplacementNames =
struct
  local
    open Terms Names Symbols CodeNames QuantifierNames SequentNames
    val v = Variable
    val (i, p, q, p', q', l, a, b) = (v "i", v "p", v "q", v "p'", v "q'", v "l", v "a", v "b")
    fun ins c ts = List.map (fn t => In (t, c)) ts
    fun clause xs side premises result : Clauses.clause =
      let fun all_of [p] = p | all_of (p :: ps) = And (p, all_of ps) | all_of [] = Not False
      in {variables = xs, side = all_of side, premises = premises, result = result} end
  in
    (* (l, (a, (b, (x, y)))): y is x with some occurrences of the formula a replaced by the formula b. No variable that is
       quantified in x above a replaced occurrence is free in a formula of the list l *)
    fun Fivefold (l, a, b, x, y) = Ordered (l, Quadruple (a, b, x, y))
    fun replaced_clauses (w, f, nf) (ls, oc) =
      let
        val here = ins ls [l] @ ins f [a, b]
        fun rule xs side premises (x, y) =
          clause (["l", "a", "b"] @ xs) (here @ side) (List.map (fn (x, y) => Fivefold (l, a, b, x, y)) premises) (Fivefold (l, a, b, x, y))
      in [rule ["p"] (ins f [p]) [] (p, p),
          rule [] [] [] (a, b),
          rule ["p", "q", "p'", "q'"] (ins f [p, q, p', q']) [(p, p'), (q, q')] (To (p, q), To (p', q')),
          rule ["i", "p", "p'"] (ins w [i] @ ins f [p, p'] @ [free_in_none (f, oc, nf) (i, l)]) [(p, p')] (All (i, p), All (i, p'))] end
    (* (l, x): x is provable from the assumptions in the list l, by the rules in ../Stage02/kernel.ML. re: the class for replaced *)
    fun stage02_clauses (w, f, nf, ff, su) (ls, oc, re, s) =
      sequent_clauses (w, f, nf, ff, su) (ls, oc, s) @
      [clause ["l", "a", "b", "p", "p'"] (ins ls [l] @ ins f [a, b, p, p'] @ [In (Fivefold (l, a, b, p, p'), re)])
         [Ordered (l, To (a, b)), Ordered (l, To (b, a))] (Ordered (l, To (p, p')))]
    local
      val (w, f, nf, ff, su, ls, oc, re, s) = (v "w", v "f", v "nf", v "ff", v "su", v "ls", v "oc", v "re", v "s")
      val replaced = symbol "replaced" ["w", "f", "nf", "ls", "oc"] (Clauses.Least (replaced_clauses (w, f, nf) (ls, oc)))
      val stage02 = symbol "stage02" ["w", "f", "nf", "ff", "su", "ls", "oc", "re", "s"]
        (Clauses.Least (stage02_clauses (w, f, nf, ff, su) (ls, oc, re, s)))
    in
      fun Replaced (w, f, nf) (ls, oc) = replaced [w, f, nf, ls, oc]
      fun Stage02Proofs (w, f, nf, ff, su) (ls, oc, re, s) = stage02 [w, f, nf, ff, su, ls, oc, re, s]
    end
    (* for the formulas with variables from w *)
    fun ReplacedIn w = let val f = QFormulas w in Replaced (w, f, NotFree w) (Lists f, Occurs (f, Lists f)) end
    fun Stage02Theorems w s =
      let val f = QFormulas w
      in Stage02Proofs (w, f, NotFree w, FreeFor (w, f, NotFree w), Substitution (w, f)) (Lists f, Occurs (f, Lists f), ReplacedIn w, s) end
  end
end;

functor Replacement (structure Before : STAGE03 structure S : STAGE04 where type stage03 = Before.theorem
                     val definitions : Kernel.theorem list) :
sig
  (* w, s, l, a, b, x, y: if (l, a, b, x, y) is in ReplacedIn w, and Stage01 proves (a -> b) and (b -> a) from l, then it proves
     (x -> y) and (y -> x) from l. For sets l, a, b, x, y *)
  val replacement : S.theorem
  (* w, s, z: the theorems of Stage02 are theorems of Stage01 *)
  val stage02_to_stage01 : S.theorem
end =
struct
  structure M = Natural (structure Before = Before structure S = S val definitions = definitions)
  open Terms S M.H.Tools.Rules M Names M.H QuantifierNames SequentNames ReplacementNames
  val (a, b, re, st) = (v "a", v "b", v "re", v "st")
  val (p', q') = (v "p'", v "q'")
  val sequents = I.assumed sq (sequent_clauses base (ls, oc, s))
  val relation = I.assumed re (replaced_clauses (w, f, nf) (ls, oc))
  val stage02 = I.assumed st (stage02_clauses base (ls, oc, re, s))

  fun both_ways ts =
    case ts of
      [l, a, b, x, y] => chain [proves l (To (a, b)), proves l (To (b, a))] (And (proves l (To (x, y)), proves l (To (y, x))))
    | _ => raise Fail "both_ways"
  val replacement_v =
    let
      val hyps = [proves l (To (a, b)), proves l (To (b, a))]
      fun logic known = at_list (#closed sequents) l known
      (* proof: from the premises, the two directions for the results c and d *)
      fun step premises (c, d) proof known =
        let
          val more = List.map assume hyps @ known
          val more = List.map (fn (x, y) => from_tuple both_ways [l, a, b, x, y] known) premises @ more
          val (one, two) = proof more
          val th = given hyps (by [one, two] (And (proves l (To (term c, term d)), proves l (To (term d, term c)))))
          val sets = set_of (formula known c) :: set_of (formula known d) :: sets_of [l, a, b] @ known
        in to_tuple both_ways [l, a, b, term c, term d] sets th end
      fun way known (c, d) = by known (proves l (To (term c, term d)))
      val (cp, cq, cp', cq') = (V p, V q, V p', V q')
    in over_tuples [l, a, b, x, y] relation both_ways
      [step [] (cp, cp) (fn known => let val th = #identity (logic known) cp in (th, th) end),
       step [] (V a, V b) (fn known => (way known (V a, V b), way known (V b, V a))),
       step [(p, p'), (q, q')] (T (cp, cq), T (cp', cq')) (fn known =>
         (#composed (logic known) (cp, cq) (cp', cq') (way known (cp', cp)) (way known (cq, cq')),
          #composed (logic known) (cp', cq') (cp, cq) (way known (cp, cp')) (way known (cq', cq)))),
       step [(p, p')] (A (i, cp), A (i, cp')) (fn known =>
         (all_monotone (#closed sequents) l known i (cp, cp') (way known (cp, cp')),
          all_monotone (#closed sequents) l known i (cp', cp) (way known (cp', cp))))] end

  (* each clause of Stage02 but the last is a clause of Stage01 *)
  val stage02_v =
    let
      val property = ("z", In (v "z", sq))
      val goals = #goals stage02 property
      fun variables_before (Forall (x, p)) = x :: variables_before p | variables_before _ = []
      fun step (n, goal) = prove goal (fn known =>
        case List.drop (#closed sequents, n) of
          th :: _ => by (values th (List.map v (variables_before goal)) :: known) (last goal)
        | [] =>
            let val h = from_tuple both_ways [l, a, b, p, p'] (use (by known (In (Fivefold (l, a, b, p, p'), re)))
                          (values replacement_v [Fivefold (l, a, b, p, p')]) :: known)
            in by (h :: known) (proves l (To (p, p'))) end)
      and last (Forall (_, p)) = last p | last (Implies (_, p)) = last p | last p = p
    in #induction stage02 property (List.map step (ListPair.zip (List.tabulate (List.length goals, fn n => n), goals))) end

  fun for_classes ws classes th = close ws (for_basic_classes (List.foldl (fn (m, th) => with_class m th) th classes))
  val sequents_here = meaning ("sq", Sequents base (ls, oc, s), sequent_clauses base (ls, oc, s))
  val relation_here = meaning ("re", Replaced (w, f, nf) (ls, oc), replaced_clauses (w, f, nf) (ls, oc))
  val stage02_here = meaning ("st", Stage02Proofs base (ls, oc, re, s), stage02_clauses base (ls, oc, re, s))
  val replacement =
    let val ts = [l, a, b, x, y]
        val h = In (tuple ts, re)
        val hyps = List.map Set ts @ [h]
        val known = List.map assume hyps
        val th = from_tuple both_ways ts (use (assume h) (values replacement_v [tuple ts]) :: known)
    in for_classes ["w", "s", "l", "a", "b", "k.x", "k.y"] [sequents_here, relation_here] (given hyps th) end
  val stage02_to_stage01 = for_classes ["w", "s"] [stage02_here, sequents_here, relation_here] stage02_v
end;
