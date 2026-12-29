(* theory_chain/Stage04/kernel.ML: the kernel of Stage04. Load after ../Stage03/kernel.ML and language.ML. Trusted: this
   whole file, language.ML, and the kernels of Stage00, Stage01, Stage02 and Stage03.

   Stage04 has class terms {x | p}. Its formulas are those of language.ML, its rules are the rules of Stage01 for them,
   instantiation with a term, and the law of class terms. Every theorem of Stage03 is a theorem. Stage00/workshop/class_terms
   proves in Stage00 that this is safe: a formula without class terms that is provable here is a theorem of Stage03 already.
   No formula here has a variable that begins with "#": the theorem needs variables that Stage04 does not have. *)

signature STAGE04 =
sig
  type theorem
  type stage03                                               (* the theorems of the stage before *)
  val assumptions : theorem -> Terms.formula list            (* without repetitions *)
  val statement : theorem -> Terms.formula

  val stage03 : stage03 -> theorem                           (* a theorem without assumptions *)
  val assume : Terms.formula -> theorem
  val discharge : Terms.formula -> theorem -> theorem        (* from q: (p -> q), without the assumption p *)
  val modus_ponens : theorem -> theorem -> theorem           (* from p and (p -> q): q, from the assumptions of both *)
  (* from p: (all x p), if x is not free in the assumptions of this theorem *)
  val generalisation : Terms.variable -> theorem -> theorem
  val double_negation : Terms.formula -> theorem             (* p: ((not (not p)) -> p) *)
  (* (t, x, p): ((all x p) -> p[t/x]), if the term t is free for x in p *)
  val instantiation : Terms.term * Terms.variable * Terms.formula -> theorem
  (* (k, x, p): ((x in {x | p}) iff ((exists k (x in k)) and p)), if k is not x. So x is in {x | p} exactly if x is a set
     and p. TermRules in rules.ML has this for a term instead of x *)
  val class_term : Terms.variable * Terms.variable * Terms.formula -> theorem
end;

(* The rules. This structure is open, so nothing is proved by them; only the theorems of a sealed structure count: Stage04
   below, and the kernels of later stages. *)
structure RulesOfStage04 =
struct
  open Terms
  datatype theorem = Theorem of formula list * formula
  type stage03 = Stage03.theorem
  fun assumptions (Theorem (g, _)) = g
  fun statement (Theorem (_, p)) = p
  fun without p g = List.filter (fn q => q <> p) g
  fun join g h = g @ List.filter (fn q => not (List.exists (fn p => p = q) g)) h

  fun stage03 th =
    if List.null (Stage03.assumptions th) then Theorem ([], checked (plain (Stage03.statement th)))
    else raise Fail "stage03: the theorem has assumptions"
  fun assume p = Theorem ([checked p], p)
  fun discharge p (Theorem (g, q)) = Theorem (without p g, Implies (checked p, q))
  fun modus_ponens (Theorem (g, p)) (Theorem (h, Implies (p', q))) =
        if p = p' then Theorem (join g h, q) else raise Fail "modus_ponens: another premise"
    | modus_ponens _ _ = raise Fail "modus_ponens: not an implication"
  fun generalisation x (Theorem (g, p)) =
    if List.exists (free x) g then raise Fail ("generalisation: " ^ x ^ " is free in an assumption")
    else Theorem (g, checked (Forall (x, p)))
  fun double_negation p = Theorem ([], checked (Implies (Not (Not p), p)))
  fun instantiation (t, x, p) =
    if free_for (t, x, p) then Theorem ([], checked (Implies (Forall (x, p), substitute (t, x, p))))
    else raise Fail "instantiation: the term is not free for the variable"
  fun class_term (k, x, p) =
    if k = x then raise Fail "class_term: the bound variable is the element"
    else Theorem ([], checked (Iff (In (Variable x, Class (x, p)), And (Exists (k, In (Variable x, Variable k)), p))))
end;

structure Stage04 :> STAGE04 where type stage03 = Stage03.theorem = RulesOfStage04;
