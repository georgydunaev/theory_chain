(* theory_chain/Stage00/workshop/deduction_propositional/proof.ML: if B is provable from s together with A, then
   (A -> B) is provable from s. Load after logic.ML. Untrusted: BASE checks each theorem. *)
structure Proof =
struct
  local
    open BaseLanguage BasePairs BaseInference Inductive Logic
    structure D = BaseTrees
    structure H = Hilbert
    val A = Var a
  in
    (* by induction over the proof from s2 *)
    val deduction = lemma (
      induct Pt [] (fn [x] => Meta ("Ps", [code (To (A, Var x))]) | _ => raise Empty) (fn name => fn facts => fn hyps =>
        let
          val facts = D.assume a_is_formula :: facts
          val {k, s = frege, mp, run, lam, identity, ...} = H.logic Ps Fm facts
          val [u] = #args (find_rule Pt name)
          (* a formula that is provable from s: also (A -> it) *)
          fun lifted th = #2 (mp (k u A) (u, th))
        in
          case (name, hyps) of
            ("assumption", _) =>
              let
                val x = v "p1"
                val goal = Meta ("Ps", [code (To (A, p))])
                val here = D.impI (mem x s) (lifted (mps (use_rule Ps "assumption" [] [x]) [form Fm facts p, D.assume (mem x s)]))
                val same = D.impI (eq x a) (rewrite "m!" (Meta ("Ps", [code (To (A, P "m!"))])) (sym (D.assume (eq x a))) (#2 (identity A)))
                val either = at [x] (D.assume one_more)
              in ground [either, find_fact facts (mem x s2), here, same] goal end
          | ("mp", [hp, hpq]) => #2 (mp (mp (frege A p q) (To (A, To (p, q)), hpq)) (To (A, p), hp))
          | _ =>      (* an axiom *)
              let val c = find_rule Ps name
              in lifted (mps (use_rule Ps name [] (names (#vars c))) (List.map (form Fm facts o P) (#vars c))) end
        end))
  end
end;
