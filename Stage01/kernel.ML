(* theory_chain/Stage01/kernel.ML: the kernel of Stage01. Load after ../Stage00/kernel.ML. Trusted: this whole
   file and the kernel of Stage00.

   Stage01 is Stage00 with proofs from assumptions. A theorem is a list of assumptions and a formula. Every theorem
   of Stage00 is a theorem without assumptions; so the axioms and the definitions are those of Stage00.
   Stage00/workshop/deduction proves in Stage00 that these rules are safe: if B is provable from a1, ..., an, then
   (an -> (... -> (a1 -> B))) is a theorem of Stage00. *)

signature STAGE01 =
sig
  type theorem
  val assumptions : theorem -> Language.formula list         (* without repetitions *)
  val statement : theorem -> Language.formula

  val stage00 : Kernel.theorem -> theorem                    (* no assumptions *)
  val assume : Language.formula -> theorem                   (* p, from the assumption p *)
  val discharge : Language.formula -> theorem -> theorem     (* from q: (p -> q), without the assumption p *)
  val modus_ponens : theorem -> theorem -> theorem           (* from p and (p -> q): q, from the assumptions of both *)
  (* from p: (all x p), if x is not free in the assumptions of this theorem *)
  val generalisation : Language.variable -> theorem -> theorem
end;

(* The rules. This structure is open: anybody can build its theorems. So nothing is proved by them; only the
   theorems of a sealed structure count: Stage01 below, and Stage02 in ../Stage02/kernel.ML, which adds a rule. *)
structure RulesOfStage01 =
struct
  open Language
  datatype theorem = Theorem of formula list * formula
  fun assumptions (Theorem (g, _)) = g
  fun statement (Theorem (_, p)) = p
  fun without p g = List.filter (fn q => q <> p) g
  fun join g h = g @ List.filter (fn q => not (List.exists (fn p => p = q) g)) h

  fun stage00 th = Theorem ([], Kernel.statement th)
  fun assume p = Theorem ([p], p)
  fun discharge p (Theorem (g, q)) = Theorem (without p g, Implies (p, q))
  fun modus_ponens (Theorem (g, p)) (Theorem (h, Implies (p', q))) =
        if p = p' then Theorem (join g h, q) else raise Fail "modus_ponens: another premise"
    | modus_ponens _ _ = raise Fail "modus_ponens: not an implication"
  fun generalisation x (Theorem (g, p)) =
    if List.exists (free x) g then raise Fail ("generalisation: " ^ x ^ " is free in an assumption")
    else Theorem (g, Forall (x, p))
end;

structure Stage01 :> STAGE01 = RulesOfStage01;
