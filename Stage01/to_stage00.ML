(* theory_chain/Stage01/to_stage00.ML: proofs in Stage01 as proofs in Stage00. Load after kernel.ML. Untrusted: the
   result is a theorem of the kernel of Stage00.

   ToStage00 has the operations of the kernel of Stage01, so a proof that is written as a functor over STAGE01 runs
   in both. Here a theorem is a proof term, and discharge removes an assumption from it as in the proof of the
   deduction theorem. Each discharge may make the term several times longer, so this is for small proofs. *)
structure ToStage00 :
sig
  include STAGE01
  (* a theorem without assumptions, with the same formula *)
  val result : theorem -> Kernel.theorem
end =
struct
  open Language
  datatype term =
      Theorem of Kernel.theorem
    | Assumed of formula
    | Apply of theorem * theorem                 (* p -> q,  p *)
    | General of variable * theorem
  withtype theorem = {assumptions : formula list, statement : formula, term : term}
  fun assumptions (a : theorem) = #assumptions a
  fun statement (a : theorem) = #statement a
  fun uses p a = List.exists (fn q => q = p) (assumptions a)

  fun stage00 th : theorem = {assumptions = [], statement = Kernel.statement th, term = Theorem th}
  fun assume p : theorem = {assumptions = [p], statement = p, term = Assumed p}
  fun modus_ponens a f : theorem =
    case statement f of
      Implies (p, q) =>
        if p = statement a then
          {assumptions = assumptions a @ List.filter (fn p => not (uses p a)) (assumptions f), statement = q, term = Apply (f, a)}
        else raise Fail "modus_ponens: another premise"
    | _ => raise Fail "modus_ponens: not an implication"
  fun generalisation x a : theorem =
    if List.exists (free x) (assumptions a) then raise Fail ("generalisation: " ^ x ^ " is free in an assumption")
    else {assumptions = assumptions a, statement = Forall (x, statement a), term = General (x, a)}

  fun discharge p a =
    let
      val q = statement a
      fun mp f x = modus_ponens x f
    in
      if not (uses p a) then mp (stage00 (Kernel.weakening (q, p))) a
      else case #term a of
        Assumed _ =>                                                               (* q is p *)
          let val pp = Implies (p, p)
          in mp (mp (stage00 (Kernel.frege (p, pp, p))) (stage00 (Kernel.weakening (p, pp)))) (stage00 (Kernel.weakening (p, p))) end
      | Apply (f, x) => mp (mp (stage00 (Kernel.frege (p, statement x, q))) (discharge p f)) (discharge p x)
      | General (x, b) =>                                                          (* x is not free in p *)
          mp (stage00 (Kernel.quantified_implication (x, p, statement b))) (generalisation x (discharge p b))
      | Theorem _ => raise Fail "discharge: a theorem of Stage00 has no assumptions"
    end

  fun result a =
    case (assumptions a, #term a) of
      ([], Theorem th) => th
    | ([], Apply (f, x)) => Kernel.modus_ponens (result x) (result f)
    | ([], General (x, b)) => Kernel.generalisation x (result b)
    | _ => raise Fail "result: an assumption is left"
end;
