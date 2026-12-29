(* theory_chain/Stage02/kernel.ML: the kernel of Stage02. Load after ../Stage01/kernel.ML. Trusted: this whole file
   and the kernels of Stage00 and Stage01.

   Stage02 is Stage01 with replacement of equivalent formulas. Stage00/workshop/replacement proves in Stage00 that
   the new rule is safe: what it proves is a theorem of Stage01 already. *)

signature STAGE02 =
sig
  include STAGE01
  (* from (a -> b), (b -> a) and formulas (c, c'): (c -> c'), from the assumptions of both, if c' is c with some
     occurrences of a replaced by b, and no variable that is quantified in c above a replaced occurrence is free in
     these assumptions *)
  val replace : theorem -> theorem -> Language.formula * Language.formula -> theorem
end;

(* The rules. Like RulesOfStage01 this structure is open, so nothing is proved by them; only the theorems of a sealed
   structure count: Stage02 below, and Stage03 in ../Stage03/kernel.ML, which adds a rule. *)
structure RulesOfStage02 =
struct
  open Language RulesOfStage01
  fun stage01 th = Theorem (Stage01.assumptions th, Stage01.statement th)

  (* the four clauses in THEOREM.md; g: the assumptions *)
  fun replaced g (a, b) (c, c') =
    c = c' orelse (c = a andalso c' = b) orelse
    (case (c, c') of
       (Implies (p, q), Implies (p', q')) => replaced g (a, b) (p, p') andalso replaced g (a, b) (q, q')
     | (Forall (x, p), Forall (y, p')) => x = y andalso not (List.exists (free x) g) andalso replaced g (a, b) (p, p')
     | _ => false)
  fun replace (Theorem (g, ab)) (Theorem (h, ba)) (c, c') =
    case ab of
      Implies (a, b) =>
        if ba <> Implies (b, a) then raise Fail "replace: the premises are not (a -> b) and (b -> a)"
        else if replaced (join g h) (a, b) (c, c') then Theorem (join g h, Implies (c, c'))
        else raise Fail "replace: the second formula does not come from the first one by an allowed replacement"
    | _ => raise Fail "replace: not an implication"
end;

structure Stage02 :>
sig
  include STAGE02
  val stage01 : Stage01.theorem -> theorem                   (* the same assumptions and formula *)
end = RulesOfStage02;
