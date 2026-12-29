(* theory_chain/Stage00/workshop/equality/proof.ML: every proof in Stage03 becomes a proof in Stage02. Load after
   logic.ML and ../replacement/proof.ML. Untrusted: BASE checks each theorem. ../../../Stage03/THEOREM.md has the proof
   on paper; the names Lemma 1, 2, 3 are from there. *)
structure Proof =
struct
  local
    open BaseLanguage BasePairs BaseInference Inductive Logic Hilbert
    structure D = BaseTrees
    structure Replacement = Proof
    val (i, j, k, c) = (v "i", v "j", v "k", v "c")
    fun sq l x = Meta ("Sq", [code l, code x])
    fun turned th = (* a <> b. Gives b <> a *)
      case D.concl th of Imp (Eq (a, b), Bot) => discharge (eq b a) (fn h => D.impE th (sym h)) | _ => raise BASE "turned"
  in
    structure Replacement = Replacement
    val E = same k (i, j)
    val given = [mem i w, mem j w, mem k w, differ k i, differ k j]
    val (x', e, u, x, y) = (P "x'", P "e", P "u", P "x", P "y")
    fun only f = Cons (f, Nil)                              (* the list of the one assumption f *)
    fun nothing_in_nil u h goal = cases Oc [] [u, Nil] [] h goal (fn _ => fn _ => fn _ => raise BASE "Nil")
    fun with_formula f facts = form Fm facts f :: facts
    fun assumed facts f =
      mps (use_rule Sq "assumption" [] [code (only f), code f])
        [form Ls facts (only f), form Fm facts f, mps (use_rule Oc "here" [] [code f, code Nil]) [form Fm facts f, form Ls facts Nil]]
    (* Below, codes that are written out make every step large. So the lemmas are about names, where possible. *)

    (* ---- from (not (x -> (not y))), which is (x and y): x, and y; and back ---- *)
    val both = Not (To (x, Not y))
    fun about_and hs prove =
      let
        val hs = [Meta ("Ls", [code u]), Meta ("Fm", [code x]), Meta ("Fm", [code y])] @ hs
        val facts = List.map D.assume hs
      in lemma (generalise ["u", "x", "y"] hs (prove (find_fact facts) (logic_in [(u, hd facts)] Sq Fm facts))) end
    val and_parts = about_and [sq u both] (fn known => fn {lam, run, by_clause, fm, k = weakening, ...} =>
      let
        val it = Step (both, known (sq u both))
        fun by_contradiction p a = #2 (run (Ap (Step (To (Not (Not p), p), by_clause "double_negation" [code p] [fm p]), lam (1, Not p) a)))
      in D.conjI (by_contradiction x (Ap (it, lam (2, x) (Ap (Step (weakening Falsum y), Ap (Assumed (1, Not x), Assumed (2, x)))))))
           (by_contradiction y (Ap (it, lam (2, x) (Assumed (1, Not y))))) end)
    val and_intro = about_and [sq u x, sq u y] (fn known => fn {lam, run, ...} =>
      let val f = To (x, Not y)
      in #2 (run (lam (1, f) (Ap (Ap (Assumed (1, f), Step (x, known (sq u x))), Step (y, known (sq u y)))))) end)
    (* ---- a theorem without assumptions, from the assumptions in u ---- *)
    val more_assumptions =
      let
        val hs = [Meta ("Ls", [code u]), Meta ("Fm", [code x]), sq Nil x]
        val facts = List.map D.assume hs
        val contained = D.allI "x'" (discharge (occurs_in x' Nil) (fn h => nothing_in_nil x' h (occurs_in x' u)))
      in lemma (generalise ["u", "x"] hs (mps (use_rule Sq "more" [] [code Nil, code u, code x])
           [form Ls facts Nil, hd facts, List.nth (facts, 1), contained, List.nth (facts, 2)])) end
    fun without_assumptions facts l f th = mps (at [code l, code f] more_assumptions) [form Ls facts l, form Fm facts f, th]

    (* ---- if n is not free in e, then in no formula of the list of e ---- *)
    val not_in_only =
      let
        val n = v "n"
        val hs = [Meta ("Fm", [code e]), not_free n e]
        val facts = List.map D.assume hs
      in lemma (generalise ["n", "e"] hs (D.allI "x'" (discharge (occurs_in x' (only e)) (fn h =>
           cases Oc [] [x', only e] facts h (not_free n x') (fn _ => fn prems => fn left =>
             case (List.find (fn th => case D.concl th of Meta ("Oc", _) => true | _ => false) prems, left) of
               (SOME th, _) => nothing_in_nil x' th (not_free n x')
             | (_, (_, _, eq) :: _) => rewrite "m!" (not_free n (P "m!")) (if #1 (sides eq) = v "x'" then sym eq else eq) (List.nth (facts, 1))
             | _ => raise BASE "not_in_only"))))) end

    (* ---- n is not free in the formula (i = j), if it is neither i nor j ---- *)
    val not_in_equality =
      let
        val n = v "n"
        val hs = given @ [mem n w, differ n i, differ n j]
        val facts = List.map D.assume hs
        val known = find_fact facts
        val (hn, hk) = (known (mem n w), known (mem k w))
        val body = both_ways (Member (k, i), Member (k, j))
        val fb = form Fm facts body
        fun free_nowhere h u =                               (* h: n is not k *)
          case u of
            Falsum => mps (use_rule Nf "falsum" [n] []) [hn]
          | To (p, q) => mps (use_rule Nf "to" [n] [code p, code q]) [hn, form Fm facts p, form Fm facts q, free_nowhere h p, free_nowhere h q]
          | Member (_, b) => mps (use_rule Nf "member" [n] [k, b]) [hn, hk, known (mem b w), h, turned (known (differ n b))]
          | _ => raise BASE "free_nowhere"
        val goal = not_free n E
        val other = D.assume (neg goal)
        val bound = mps (use_rule Nf "bound" [k] [code body]) [hk, fb]
        val h = discharge (eq k n) (fn same => D.impE other (rewrite "m!" (not_free (v "m!") E) same bound))
      in lemma (generalise ["i", "j", "k", "n"] hs
           (D.raa goal (D.impE other (mps (use_rule Nf "forall" [n] [k, code body]) [hn, hk, fb, free_nowhere h body])))) end

    (* what Lemmas 1 and 2 say about the assumption e and the variable c, with the atom f *)
    fun exchange_in f e = conj (sq (only e) (To (f i, f j))) (sq (only e) (To (f j, f i)))
    fun element c n = Member (c, n)
    fun class c n = Member (n, c)

    (* ---- Lemma 1: from (i = j): ((c in i) -> (c in j)) and ((c in j) -> (c in i)) ---- *)
    val elements = lemma (
      let
        val hs = given @ [mem c w]
        val facts = with_formula E (List.map D.assume hs)
        val known = find_fact facts
        val l = only E
        val {fm, mp, by_clause, ...} = logic_in [(l, form Ls facts l)] Sq Fm facts
        val (hc, hk) = (known (mem c w), known (mem k w))
        (* c is free for k in the formula, and what the substitution gives *)
        fun put u =
          case u of
            Falsum => (Falsum, mps (use_rule Ff "falsum" [c, k] []) [hc, hk], mps (use_rule Su "falsum" [c, k] []) [hc, hk])
          | To (p, q) =>
              let val ((p2, fp, sp), (q2, fq, sq)) = (put p, put q)
                  val us = [p, q, p2, q2]
              in (To (p2, q2), mps (use_rule Ff "to" [c, k] [code p, code q]) [hc, hk, fm p, fm q, fp, fq],
                  mps (use_rule Su "to" [c, k] (List.map code us)) ([hc, hk] @ List.map fm us @ [sp, sq])) end
          | Member (_, a) =>
              let val ha = known (mem a w)
                  val stays = ground [turned (known (differ k a)), D.refl a] (becomes (c, k) a a)
                  val moves = ground [D.refl k, D.refl c] (becomes (c, k) k c)
              in (Member (c, a), mps (use_rule Ff "member" [c, k] [k, a]) [hc, hk, hk, ha],
                  mps (use_rule Su "member" [c, k] [k, a, c, a]) [hc, hk, hk, ha, hc, ha, moves, stays]) end
          | _ => raise BASE "put"
        val body = both_ways (Member (k, i), Member (k, j))
        val (at_c, ff, su) = put body
        val instantiated = by_clause "instantiation" [k, c, code body, code at_c] [hk, hc, fm body, fm at_c, ff, su]
        val (_, th) = mp (To (E, at_c), instantiated) (E, assumed facts E)
        val (p, q) = (To (Member (c, i), Member (c, j)), To (Member (c, j), Member (c, i)))
      in generalise ["i", "j", "k", "c"] hs (mps (at [code l, code p, code q] and_parts) [form Ls facts l, fm p, fm q, th]) end)

    (* ---- Lemma 2: from (i = j): ((i in c) -> (j in c)) and ((j in c) -> (i in c)) ---- *)
    val classes = lemma (
      let
        val hs = given @ [mem c w]
        val facts = with_formula E (List.map D.assume hs)
        val known = find_fact facts
        val l = only E
        val {fm, mp, by_clause, ...} = logic_in [(l, form Ls facts l)] Sq Fm facts
        fun use (a, b) equal =
          let val f = To (Member (a, c), Member (b, c))
              val e = same k (a, b)
              val ext = mps (at [a, b, c, k] (D.assume extensional)) (List.map known [mem a w, mem b w, mem c w, mem k w, differ k a, differ k b])
          in #2 (mp (To (e, f), without_assumptions facts l (To (e, f)) ext) (e, equal)) end
        (* (j = i) *)
        val here = mps (at [i, j, k, k] elements) (List.map known given @ [known (mem k w)])
        val (a, b) = (Member (k, i), Member (k, j))
        val (p, q) = (To (b, a), To (a, b))
        val inner = mps (at [code l, code p, code q] and_intro) [form Ls facts l, fm p, fm q, D.conjE2 here, D.conjE1 here]
        val body = both_ways (b, a)
        val bound = mps (use_rule Nf "bound" [k] [code (both_ways (a, b))]) [known (mem k w), fm (both_ways (a, b))]
        val none = mps (at [k, code E] not_in_only) [fm E, bound]
        val back = by_clause "gen" [k, code body] [known (mem k w), fm body, none, inner]
      in generalise ["i", "j", "k", "c"] hs (D.conjI (use (i, j) (assumed facts E)) (use (j, i) back)) end)

    (* ---- Lemma 3 for any formula e that has the properties of (i = j) which the proof uses ---- *)
    val conditions_on_e =
      [mem i w, mem j w, Meta ("Fm", [code e]),
       all "n'" (imps [mem (v "n'") w, differ (v "n'") i, differ (v "n'") j] (not_free (v "n'") e)),
       all "n'" (Imp (mem (v "n'") w, conj (exchange_in (element (v "n'")) e) (exchange_in (class (v "n'")) e)))]
    val exchange_from = lemma (D.allI "i" (D.allI "j" (D.allI "e" (induct Le [i, j]
      (fn [x, y] => imps conditions_on_e (conj (sq (only e) (To (Var x, Var y))) (sq (only e) (To (Var y, Var x)))) | _ => raise Empty)
      (fn name => fn facts => fn hyps => generalise [] conditions_on_e (
        let
          val given = List.map D.assume conditions_on_e
          val facts = given @ facts
          val known = find_fact facts
          val l = only e
          val (p, q, p2, q2) = (P "p1", P "q1", P "p2", P "q2")
          fun at_variable n = mps (at [n] (List.nth (given, 4))) [known (mem n w)]
          val {identity, lam, run, ...} = logic_in [(l, form Ls facts l)] Sq Fm facts
          val {compose, quantified} = Replacement.inside facts l
          val hyps = List.map (fn h => let val h = mps h given in (D.conjE1 h, D.conjE2 h) end) hyps
        in case (name, hyps) of
             ("same", _) => let val th = #2 (identity p) in D.conjI th th end
           | ("left", _) => D.conjE2 (at_variable (v "c1"))
           | ("right", _) => D.conjE1 (at_variable (v "c1"))
           | ("both", _) =>                                  (* (i in i), (j in i), (j in j) *)
               let
                 val (one, two) = (D.conjE2 (at_variable i), D.conjE1 (at_variable j))
                 val (u, m, u2) = (Member (i, i), Member (j, i), Member (j, j))
                 fun follow x y z one two =
                   #2 (run (lam (1, x) (Ap (Step (To (y, z), two), Ap (Step (To (x, y), one), Assumed (1, x))))))
               in D.conjI (follow u m u2 (D.conjE1 one) (D.conjE1 two)) (follow u2 m u (D.conjE2 two) (D.conjE2 one)) end
           | ("to", [(hp, hp'), (hq, hq')]) => D.conjI (compose (p, p2, hp') (q, q2, hq)) (compose (p2, p, hp) (q2, q, hq'))
           | ("forall", [(hp, hp')]) =>
               let
                 val n = v "k1"
                 val not_in_e = mps (at [n] (List.nth (given, 3))) (List.map known [mem n w, differ n i, differ n j])
                 val quantified = quantified (n, mps (at [n, code e] not_in_only) [known (Meta ("Fm", [code e])), not_in_e])
               in D.conjI (quantified (p, p2, hp)) (quantified (p2, p, hp')) end
           | _ => raise Empty
        end))))))

    (* ---- Lemma 3: if y is x with some i replaced by j, then (x -> y) and (y -> x) are provable from (i = j) ---- *)
    val equal_variables = lemma (
      let
        val hs = given @ [exchanged (i, j) x y]
        val facts = with_formula E (List.map D.assume hs)
        val known = find_fact facts
        val n = v "n'"
        val not_free_in_it = D.allI "n'" (generalise [] [mem n w, differ n i, differ n j]
          (mps (at [i, j, k, n] not_in_equality) (List.map known given @ List.map D.assume [mem n w, differ n i, differ n j])))
        val lemmas_1_2 = D.allI "n'" (discharge (mem n w) (fn h =>
          let val ths = List.map known given @ [h]
          in D.conjI (mps (at [i, j, k, n] elements) ths) (mps (at [i, j, k, n] classes) ths) end))
        val th = mps (at [code x, code y] (at [i, j, code E] exchange_from)) [known (exchanged (i, j) x y)]
      in generalise ["i", "j", "k", "x", "y"] hs
           (mps th [known (mem i w), known (mem j w), form Fm facts E, not_free_in_it, lemmas_1_2]) end)

    (* ---- the theorem: if x is provable from l in Stage03, then in Stage02 ---- *)
    fun same_clause old new name facts hyps =
      let
        val {vars, prems, ...} = find_rule new name
        fun premises (Rec _ :: ps) (_ :: ths) (h :: hs) = h :: premises ps ths hs
          | premises (_ :: ps) (th :: ths) hs = th :: premises ps ths hs
          | premises _ _ _ = []
      in mps (use_rule old name [] (names vars)) (premises prems facts hyps) end
    val stage01_in_stage02 = lemma (induct Sq [] (fn ts => holds Sr [] ts) (fn name => fn facts => fn hyps => same_clause Sr Sq name facts hyps))
    val stage03_to_stage02 = lemma (induct Sl [] (fn ts => holds Sr [] ts) (fn name => fn facts => fn hyps =>
      if name <> "equal" then same_clause Sr Sl name facts hyps else
        let
          val known = find_fact facts
          val (l1, p, p2) = (P "l1", P "p1", P "p2")
          val (i, j, k) = (v "i1", v "j1", v "k1")
          val e = same k (i, j)
          val f = To (e, To (p, p2))
          val from_e = D.conjE1 (mps (at [i, j, k, code p, code p2] equal_variables)
            (List.map known [mem i w, mem j w, mem k w, differ k i, differ k j, exchanged (i, j) p p2]))
          val (ls, fm) = (form Ls facts, form Fm facts)
          val th = mps (use_rule Sq "discharge" [] [code Nil, code e, code (To (p, p2))]) [ls Nil, fm e, fm (To (p, p2)), from_e]
          val th = without_assumptions facts l1 f th
        in mps (at [code l1, code f] stage01_in_stage02) [th] end))
  end
end;
