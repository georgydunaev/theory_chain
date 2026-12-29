(* theory_chain/Stage00/workshop/replacement/proof.ML: every proof in Stage02 becomes a proof in Stage01. Load after
   logic.ML and ../deduction/proof.ML. Untrusted: BASE checks each theorem. ../../../Stage02/THEOREM.md has the proof
   on paper; the names Lemma 1 and Lemma 2 are from there. *)
structure Proof =
struct
  local
    open BaseLanguage BasePairs BaseInference Inductive Logic
    structure D = BaseTrees
    structure Deduction = Proof
    fun sq l x = Meta ("Sq", [code l, code x])
    val i = v "i"
    val (p2, q2) = (P "p2", P "q2")
    fun by_induction r phi step = induct r [] (phi o List.map Var) (fn name => step name (#args (find_rule r name)))
    (* c or not c *)
    fun either c goal yes no =
      let val other = D.assume (neg goal)
      in D.raa goal (D.impE other (no (discharge c (fn h => D.impE other (yes h))))) end
  in
    structure Deduction = Deduction
    (* ---- Lemma 1: i is free for i in every formula x, and x[i/i] is x ---- *)
    fun ff x = Meta ("Ff", [i, i, code x])
    fun su x = Meta ("Su", [i, i, code x, code x])
    val replaced_by_itself = lemma (D.allI "i" (generalise [] [mem i w] (by_induction Fm
      (fn [x] => conj (ff x) (su x) | _ => raise Empty)
      (fn name => fn _ => fn facts => fn hyps =>
        let
          val facts = D.assume (mem i w) :: facts
          val known = find_fact facts
          val hi = known (mem i w)
          fun both clause vars ths1 vars2 ths2 =
            D.conjI (mps (use_rule Ff clause [i, i] vars) (hi :: hi :: ths1)) (mps (use_rule Su clause [i, i] vars2) (hi :: hi :: ths2))
        in case (name, hyps) of
             ("falsum", _) => both "falsum" [] [] [] []
           | ("member", _) =>
               let val (a, b) = (v "i1", v "j1")
                   val in_w = List.map known [mem a w, mem b w]
                   fun stays a = ground [D.refl a] (becomes (i, i) a a)
               in both "member" [a, b] in_w [a, b, a, b] (in_w @ in_w @ [stays a, stays b]) end
           | ("to", [hp, hq]) =>
               let val fs = List.map (form Fm facts) [p, q] val us = List.map code [p, q]
               in both "to" us (fs @ [D.conjE1 hp, D.conjE1 hq]) (us @ us) (fs @ fs @ [D.conjE2 hp, D.conjE2 hq]) end
           | (_, [hp]) =>
               let
                 val k = v "i1"
                 val (hk, fp, x) = (known (mem k w), form Fm facts p, Forall (k, p))
               in either (eq k i) (conj (ff x) (su x))
                    (fn e =>
                      let
                        val e = sym e                                 (* i = k *)
                        val none = rewrite "m!" (not_free i (Forall (v "m!", p))) e (mps (use_rule Nf "bound" [i] [code p]) [hi, fp])
                        val same = rewrite "m!" (su (Forall (v "m!", p))) e (mps (use_rule Su "bound" [i, i] [code p]) [hi, hi, fp])
                      in D.conjI (mps (use_rule Ff "absent" [i, i] [k, code p]) [hi, hi, hk, fp, none]) same end)
                    (fn h => both "forall" [k, code p] [hk, h, fp, D.conjE1 hp] [k, code p, code p] [hk, h, fp, fp, D.conjE2 hp]) end
           | _ => raise Empty
        end))))

    (* ---- the steps through -> and through a quantifier, from the assumptions in l; also for ../equality. Each is
            proved once, for names, because Lemma 2 uses it in both directions ---- *)
    fun steps_in provable =                                  (* provable: Sq, or a relation with the same clauses *)
    let
      open Hilbert
      fun sq l x = holds provable [] [code l, code x]
      val (l, u, u2, x, x2, k) = (P "l", P "u", P "u2", P "x", P "x2", v "k")
      fun fm u = Meta ("Fm", [code u])
      fun from vars hs prove =
        let
          val hs = Meta ("Ls", [code l]) :: hs
          val facts = List.map D.assume hs
        in lemma (generalise ("l" :: vars) hs (prove (find_fact facts) (logic_in [(l, hd facts)] provable Fm facts))) end
      (* from (u2 -> u) and (x -> x2): ((u -> x) -> (u2 -> x2)) *)
      val through_implication = from ["u", "u2", "x", "x2"] [fm u, fm u2, fm x, fm x2, sq l (To (u2, u)), sq l (To (x, x2))]
        (fn _ => fn {lam, run, given, ...} =>
          let val f = To (u, x)
          in #2 (run (lam (1, f) (lam (2, u2) (Ap (given (To (x, x2)), Ap (Assumed (1, f), Ap (given (To (u2, u)), Assumed (2, u2)))))))) end)
      (* from (u -> u2): ((all k u) -> (all k u2)), if k is not free in a formula of l *)
      val through_quantifier = from ["k", "u", "u2"] [mem k w, free_in_none k l, fm u, fm u2, sq l (To (u, u2))]
        (fn known => fn {mp, lam, run, given, by_clause, fm, ...} =>
          let
            val hk = known (mem k w)
            val every = Forall (k, u)
            val itself = mps (at [code u] (mps (at [k] replaced_by_itself) [hk])) [fm u]
            val at_k = by_clause "instantiation" [k, k, code u, code u] [hk, hk, fm u, fm u, D.conjE1 itself, D.conjE2 itself]
            val (f, inner) = run (lam (1, every) (Ap (given (To (u, u2)), Ap (Step (To (every, u), at_k), Assumed (1, every)))))
            val general = by_clause "gen" [k, code f] [hk, fm f, known (free_in_none k l), inner]
            val not_in_every = mps (use_rule Nf "bound" [k] [code u]) [hk, fm u]
            val move = by_clause "quantified_implication" [k, code every, code u2] [hk, fm every, fm u2, not_in_every]
          in #2 (mp (To (Forall (k, f), To (every, Forall (k, u2))), move) (Forall (k, f), general)) end)
    in fn facts => fn l =>
        let
          val (ls, fm) = (form Ls facts l, form Fm facts)
          fun compose (u, u2, back) (x, x2, th) =
            mps (at (List.map code [l, u, u2, x, x2]) through_implication) [ls, fm u, fm u2, fm x, fm x2, back, th]
          fun quantified (k, none) (u, u2, th) =
            mps (at [code l, k, code u, code u2] through_quantifier) [ls, find_fact facts (mem k w), none, fm u, fm u2, th]
        in {compose = compose, quantified = quantified} end
    end
    val inside = steps_in Sq

    (* ---- Lemma 2: if (a -> b) and (b -> a) are provable from l, and y is x with some a replaced by b, then
            (x -> y) and (y -> x) are provable from l ---- *)
    val replacement = lemma (
      let
        val (l, a, b) = (P "l", P "a", P "b")
        val given = [sq l (To (a, b)), sq l (To (b, a))]
      in D.allI "l" (D.allI "a" (D.allI "b" (induct Re (List.map code [l, a, b])
        (fn [x, y] => imps given (conj (sq l (To (Var x, Var y))) (sq l (To (Var y, Var x)))) | _ => raise Empty)
        (fn name => fn facts => fn hyps => generalise [] given (
          let
            open Hilbert
            val given = List.map D.assume given
            val facts = given @ facts
            val (known, fm) = (find_fact facts, form Fm facts)
            val {compose, quantified} = inside facts l
            val {identity, ...} = logic_in [(l, form Ls facts l)] Sq Fm facts
            val hyps = List.map (fn h => let val h = mps h given in (D.conjE1 h, D.conjE2 h) end) hyps
          in case (name, hyps) of
               ("same", _) => let val th = #2 (identity p) in D.conjI th th end
             | ("here", _) => D.conjI (hd given) (List.nth (given, 1))
             | ("to", [(hp, hp'), (hq, hq')]) =>
                 D.conjI (compose (p, p2, hp') (q, q2, hq)) (compose (p2, p, hp) (q2, q, hq'))
             | ("forall", [(hp, hp')]) =>
                 let val quantified = quantified (v "i1", known (free_in_none (v "i1") l))
                 in D.conjI (quantified (p, p2, hp)) (quantified (p2, p, hp')) end
             | _ => raise Empty
          end))))) end)

    (* ---- the theorem: if x is provable from l in Stage02, then in Stage01 ---- *)
    val stage02_to_stage01 = lemma (by_induction Sr
      (fn [l, x] => sq l x | _ => raise Empty)
      (fn name => fn _ => fn facts => fn hyps =>
        if name = "replace" then
          let val (a, b) = (P "a1", P "b1")
          in D.conjE1 (mps (at (List.map code [l, a, b, p, p2]) replacement) (find_fact facts (replaced (l, a, b) p p2) :: hyps)) end
        else       (* the same clause of Sq *)
          let
            val {vars, prems, ...} = find_rule Sr name
            fun premises (Rec _ :: ps) (_ :: ths) (h :: hs) = h :: premises ps ths hs
              | premises (_ :: ps) (th :: ths) hs = th :: premises ps ths hs
              | premises _ _ _ = []
          in mps (use_rule Sq name [] (names vars)) (premises prems facts hyps) end))

    (* ---- without assumptions: provable in Stage00 ---- *)
    val stage02_to_stage00 = lemma (
      let val x = P "x" val h = Meta ("Sr", [code Nil, code x])
      in generalise ["x"] [h] (mps (at [v "x"] Deduction.nothing_new) [mps (at [code Nil, v "x"] stage02_to_stage01) [D.assume h]]) end)
  end
end;
