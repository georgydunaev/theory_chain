(* theory_chain/Stage02/to_stage01.ML: proofs in Stage02 as proofs in Stage01. Load after kernel.ML. Untrusted: the
   result is a theorem of the kernel S.

   ToStage01 (S) has the rules of Stage02, built from those of S. With S = Stage01 it gives theorems of Stage01; with
   S = ToStage00 (../Stage01/to_stage00.ML) it goes on to Stage00. So a proof that is written as a functor over
   STAGE02 runs in all three. The proof follows Lemma 2 of THEOREM.md. A result may have fewer assumptions than in
   the kernel of Stage02: those that the proof does not use are missing. *)

(* the steps through -> and through a quantifier; also for ../Stage03/to_stage02.ML *)
functor Steps (S : STAGE01) =
struct
  local open Language S in
    fun use a f = modus_ponens a f                            (* from p and (p -> q): q *)
    (* from (p' -> p) and (q -> q'): ((p -> q) -> (p' -> q')) *)
    fun compose (p, p', back) (q, forth) =
      let val f = Implies (p, q)
      in discharge f (discharge p' (use (use (use (assume p') back) (assume f)) forth)) end
    (* from (p -> p'): ((all x p) -> (all x p')) *)
    fun quantified x p forth =
      let val every = Forall (x, p)
      in discharge every (generalisation x (use (use (assume every) (stage00 (Kernel.instantiation (x, x, p)))) forth)) end
  end
end;

functor ToStage01 (S : STAGE01) : STAGE02 where type theorem = S.theorem =
struct
  open Language S
  local structure Steps = Steps (S) open Steps in
    fun replace ab ba (c, c') =
      let
        val (a, b) = case statement ab of Implies (a, b) => (a, b) | _ => raise Fail "replace: not an implication"
        val _ = if statement ba = Implies (b, a) then () else raise Fail "replace: the premises are not (a -> b) and (b -> a)"
        (* (c -> c') and (c' -> c) *)
        fun both (c, c') =
          if c = c' then let val th = discharge c (assume c) in (th, th) end
          else if c = a andalso c' = b then (ab, ba)
          else case (c, c') of
            (Implies (p, q), Implies (p', q')) =>
              let val ((p1, p2), (q1, q2)) = (both (p, p'), both (q, q'))
              in (compose (p, p', p2) (q, q1), compose (p', p, p1) (q', q2)) end
          | (Forall (x, p), Forall (y, p')) =>
              if x <> y then raise Fail "replace: another variable"
              else let val (p1, p2) = both (p, p') in (quantified x p p1, quantified x p' p2) end
          | _ => raise Fail "replace: the second formula does not come from the first one by an allowed replacement"
      in #1 (both (c, c')) end
  end
end;
