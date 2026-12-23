(* theory_chain/Stage02/kernel_test.ML: right steps that must succeed and wrong steps that must fail. Each is tested in
   the kernel of Stage02 and in the translations to Stage01 and Stage00. Load after ../Stage01/kernel_test.ML (check,
   refused, finish), ../Stage01/derived.ML and to_stage01.ML. *)
functor Replacements (S : STAGE02) =
struct
  local open Language S structure R = Derived (S) in
    val (p, q, r) = (In ("x", "y"), In ("x", "z"), In ("z", "z"))
    val (pq, qp) = (Implies (p, q), Implies (q, p))
    val from_two = replace (assume pq) (assume qp)                          (* x is free in the assumptions *)
    fun within g h = List.all (fn p => List.exists (fn q => q = p) h) g
    fun is (g, f) a = within (assumptions a) g andalso statement a = f
    (* p and (not (not p)) are equivalent, without assumptions *)
    val nn = Not (Not p)
    val to_nn = discharge p (discharge (Not p) (modus_ponens (assume p) (assume (Not p))))
    val from_nn = stage00 (Kernel.double_negation p)
    val under = (Forall ("x", Implies (p, Forall ("y", p))), Forall ("x", Implies (nn, Forall ("y", nn))))
    (* (all x (p iff q)) -> ((all x p) -> (all x q)): the assumption has no free x *)
    val every = Forall ("x", Iff (p, q))
    val same_everywhere =
      let val e = R.all_elim "x" (assume every)
      in discharge every (replace (R.iff_left e) (R.iff_right e) (Forall ("x", p), Forall ("x", q))) end
    (* another name for a bound variable inside a formula, next to a free x and below a quantifier over y *)
    val renamed = (Forall ("y", Implies (p, Forall ("x", p))), Forall ("y", Implies (p, Forall ("t", In ("t", "y")))))
    val by_renaming = let val (there, back) = R.renaming "t" ("x", p) in replace there back renamed end
    val theorems = [("another bound variable inside a formula", by_renaming), ("replacement under quantifiers, with captures", replace to_nn from_nn under),
                    ("replacement in the other direction", replace from_nn to_nn (#2 under, #1 under)),
                    ("equivalent for all x", same_everywhere)]
    val formulas = [Implies renamed, Implies under, Implies (#2 under, #1 under), Implies (every, Implies (Forall ("x", p), Forall ("x", q)))]
    fun rules system =
      let
        fun test name ok = check (system ^ ": " ^ name) ok
        fun works name cs = test name (is ([pq, qp], Implies cs) (from_two cs))
        fun fails name cs = test (name ^ " is refused") (refused (fn () => from_two cs))
      in
        works "the whole formula" (p, q);
        works "one of two occurrences" (Implies (p, p), Implies (p, q));
        works "the premise of an implication" (Implies (p, r), Implies (q, r));
        works "a quantifier over another variable" (Forall ("u", p), Forall ("u", q));
        works "nothing replaced under a quantifier" (Implies (Forall ("x", p), p), Implies (Forall ("x", p), q));
        fails "a variable that is free in an assumption" (Forall ("x", p), Forall ("x", q));
        fails "... below another quantifier" (Forall ("u", Forall ("x", p)), Forall ("u", Forall ("x", q)));
        fails "another formula" (r, q);
        fails "the wrong direction" (q, p);
        fails "another bound variable" (Forall ("u", p), Forall ("v", q));
        fails "an implication for a quantifier" (Forall ("u", p), Implies (p, q));
        test "one direction only is refused" (refused (fn () => replace (assume pq) (assume pq) (p, q)));
        test "a premise that is no implication is refused" (refused (fn () => replace (assume p) (assume q) (p, q)));
        ListPair.appEq (fn ((name, a), f) => test name (is ([], f) a)) (theorems, formulas)
      end
  end
end;

structure InStage02 = Replacements (Stage02);
structure To01 = ToStage01 (Stage01);
structure To00 = ToStage01 (ToStage00);
structure ReplacedInStage01 = Replacements (To01);
structure ReplacedInStage00 = Replacements (To00);
val _ = InStage02.rules "Stage02";
val _ = ReplacedInStage01.rules "translation to Stage01";
val _ = ReplacedInStage00.rules "translation to Stage00";
(* The kernel keeps the assumptions of both premises. A translation may lose those it does not use. *)
val _ = check "Stage02: the assumptions of both premises are kept"
  (let open Language InStage02 in Stage02.assumptions (from_two (Implies (p, r), Implies (q, r))) = [pq, qp] end);
(* the rules of Stage01 in the kernel of Stage02 *)
structure OldRules = Proofs (Stage02);
structure OldDerived = DerivedProofs (Stage02);
val _ = OldRules.rules "rules of Stage01 in Stage02";
val _ = OldDerived.rules "derived, Stage02";
val _ = check "a theorem of Stage01 is a theorem of Stage02, with its assumptions"
  (let val a = Stage02.stage01 (Stage01.assume Language.False)
   in Stage02.assumptions a = [Language.False] andalso Stage02.statement a = Language.False end);
val _ = ListPair.appEq (fn ((name, a), (_, b)) =>
  check ("the kernel of Stage00 accepts: " ^ name) (Kernel.statement (ToStage00.result b) = Stage02.statement a))
  (InStage02.theorems, ReplacedInStage00.theorems);
val _ = finish ();
