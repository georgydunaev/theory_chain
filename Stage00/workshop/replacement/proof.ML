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
            val {mp, lam, run, identity, by_clause, ...} = logic_in [(l, form Ls facts l)] Sq Fm facts
            val hyps = List.map (fn h => let val h = mps h given in (D.conjE1 h, D.conjE2 h) end) hyps
          in case (name, hyps) of
               ("same", _) => let val th = #2 (identity p) in D.conjI th th end
             | ("here", _) => D.conjI (hd given) (List.nth (given, 1))
             | ("to", [(hp, hp'), (hq, hq')]) =>
                 let
                   (* from (u2 -> u) and (x -> x2): ((u -> x) -> (u2 -> x2)) *)
                   fun compose (u, u2, back) (x, x2, th) =
                     let val f = To (u, x)
                     in #2 (run (lam (1, f) (lam (2, u2) (Ap (Step (To (x, x2), th), Ap (Assumed (1, f), Ap (Step (To (u2, u), back), Assumed (2, u2)))))))) end
                 in D.conjI (compose (p, p2, hp') (q, q2, hq)) (compose (p2, p, hp) (q2, q, hq')) end
             | ("forall", [(hp, hp')]) =>
                 let
                   val k = v "i1"
                   val (hk, none) = (known (mem k w), known (free_in_none k l))
                   (* from (u -> u2): ((all k u) -> (all k u2)) *)
                   fun quantified (u, u2, th) =
                     let
                       val every = Forall (k, u)
                       val itself = mps (at [code u] (mps (at [k] replaced_by_itself) [hk])) [fm u]
                       val at_k = by_clause "instantiation" [k, k, code u, code u] [hk, hk, fm u, fm u, D.conjE1 itself, D.conjE2 itself]
                       val (f, inside) = run (lam (1, every) (Ap (Step (To (u, u2), th), Ap (Step (To (every, u), at_k), Assumed (1, every)))))
                       val general = by_clause "gen" [k, code f] [hk, fm f, none, inside]
                       val not_in_every = mps (use_rule Nf "bound" [k] [code u]) [hk, fm u]
                       val move = by_clause "quantified_implication" [k, code every, code u2] [hk, fm every, fm u2, not_in_every]
                     in #2 (mp (To (Forall (k, f), To (every, Forall (k, u2))), move) (Forall (k, f), general)) end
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
