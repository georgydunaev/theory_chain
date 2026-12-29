(* theory_chain/Stage03/kernel_test.ML: right steps that must succeed and wrong steps that must fail, in the kernel of
   Stage03 and in the translations to Stage02 and Stage00; then the rules for "=". Load after
   ../Stage02/kernel_test.ML (Replacements), to_stage02.ML and equality.ML. *)
functor Exchanges (S : STAGE03) =
struct
  local open Language S in
    fun same k (x, y) = Forall (k, Iff (In (k, x), In (k, y)))
    val (p, q, r) = (In ("x", "z"), In ("y", "z"), In ("z", "z"))
    fun is f a = List.null (assumptions a) andalso statement a = f
    (* below a quantifier over the bound variable of the equality; one occurrence of two; both sides of an atom *)
    val under = (Forall ("k", Implies (In ("x", "k"), In ("k", "x"))), Forall ("k", Implies (In ("y", "k"), In ("k", "x"))))
    val pairs = [("the left variable of an atom", (p, q)), ("the right variable of an atom", (In ("z", "x"), In ("z", "y"))),
                 ("both variables of an atom", (In ("x", "x"), In ("y", "y"))), ("nothing", (p, p)),
                 ("one of two occurrences", (Implies (p, p), Implies (p, q))), ("under a quantifier", under),
                 ("nothing under a quantifier over x", (Implies (p, Forall ("x", p)), Implies (q, Forall ("x", p)))),
                 ("an atom with the bound variable of the equality", (In ("x", "k"), In ("y", "k")))]
    val theorems = List.map (fn (name, cs) => (name, equal ("k", "x", "y") cs)) pairs
    val formulas = List.map (fn (_, cs) => Implies (same "k" ("x", "y"), Implies cs)) pairs
    fun rules system =
      let
        fun test name ok = check (system ^ ": " ^ name) ok
        fun fails name v cs = test (name ^ " is refused") (refused (fn () => equal v cs))
        val v = ("k", "x", "y")
      in
        ListPair.appEq (fn ((name, a), f) => test name (is f a)) (theorems, formulas);
        (* the variables of the axiom of extensionality, in another order *)
        test "the names a, b, c, v0" (is (Implies (same "v0" ("b", "a"), Implies (In ("b", "c"), In ("a", "c")))) (equal ("v0", "b", "a") (In ("b", "c"), In ("a", "c"))));
        test "the same class twice" (is (Implies (same "k" ("x", "x"), Implies (p, p))) (equal ("k", "x", "x") (p, p)));
        fails "a quantifier over the new variable" v (Forall ("y", In ("x", "y")), Forall ("y", In ("y", "y")));
        fails "a bound occurrence" v (Forall ("x", p), Forall ("x", q));
        fails "another name for a bound variable" v (Forall ("x", p), Forall ("y", q));
        fails "the other direction" v (q, p);
        fails "another variable" v (r, q);
        fails "another atom" v (p, False);
        fails "... inside an implication" v (Implies (p, r), Implies (q, p));
        fails "x as the bound variable" ("x", "x", "y") (p, q);
        fails "y as the bound variable" ("y", "x", "y") (p, q);
        fails "a defined name" v (Defined ("=", ["x", "z"]), Defined ("=", ["y", "z"]))
      end
  end
end;

(* names whose definitions quantify variables, one of them with another name inside *)
val part_definition = Kernel.define ("part", ["x", "y"], let open Language in Forall ("z", Implies (In ("z", "x"), In ("z", "y"))) end);
val between_definition = Kernel.define ("between", ["x", "y", "z"], let open Language in
  And (Defined ("part", ["x", "y"]), Forall ("x", Implies (In ("x", "y"), In ("x", "z")))) end);

functor EqualityProofs (S : STAGE03) =
struct
  local
    open Language S Equality
    structure E = EqualityRules (structure S = S val definitions = [part_definition, between_definition])
    val xy = Equal ("x", "y")
    val e = assume xy
    fun is (g, f) a = List.all (fn p => List.exists (fn q => q = p) g) (assumptions a) andalso statement a = f
    fun part a b = Defined ("part", [a, b])
    fun between a b c = Defined ("between", [a, b, c])
    val both = (Implies (In ("x", "u"), Forall ("z", part "x" "z")), Implies (In ("y", "u"), Forall ("z", part "y" "z")))
  in
    val theorems = [("x = x", E.reflexive "x"), ("from x = y: y = x", discharge xy (E.symmetric e)),
      ("transitive", discharge xy (discharge (Equal ("y", "z")) (E.transitive e (assume (Equal ("y", "z")))))),
      ("exchange in atoms and in names, under a quantifier", discharge xy (E.exchange e both))]
    val formulas = [Equal ("x", "x"), Implies (xy, Equal ("y", "x")),
      Implies (xy, Implies (Equal ("y", "z"), Equal ("x", "z"))), Implies (xy, Implies both)]
    (* longer proofs, and wrong steps: not translated to Stage00 *)
    fun more system =
      let fun test name ok = check (system ^ ": " ^ name) ok in
        test "a name in a name" (is ([xy], Implies (between "x" "x" "z", between "y" "x" "z")) (E.exchange e (between "x" "x" "z", between "y" "x" "z")));
        test "... in all its parameters" (is ([xy], Implies (between "x" "x" "x", between "y" "y" "y")) (E.exchange e (between "x" "x" "x", between "y" "y" "y")));
        test "two different occurrences of one name" (is ([xy], Implies (Implies (part "x" "x", part "x" "x"), Implies (part "y" "x", part "x" "y")))
          (E.exchange e (Implies (part "x" "x", part "x" "x"), Implies (part "y" "x", part "x" "y"))));
        test "the bound variable v0 of the definition of =" (is ([Equal ("v0", "v1")], Equal ("v1", "v0")) (E.symmetric (assume (Equal ("v0", "v1")))));
        test "a formula and an equality" (is ([xy, part "x" "z"], part "y" "z") (E.leibniz e (assume (part "x" "z")) (part "y" "z")));
        test "a quantifier over y above a name is refused" (refused (fn () => E.exchange e (Forall ("y", part "x" "y"), Forall ("y", part "y" "y"))));
        test "a name without its definition is refused" (refused (fn () => E.exchange e (Defined ("other", ["x"]), Defined ("other", ["y"]))));
        test "another name is refused" (refused (fn () => E.exchange e (part "x" "z", Equal ("y", "z"))))
      end
    fun rules system = ListPair.appEq (fn ((name, a), f) => check (system ^ ": " ^ name) (is ([], f) a)) (theorems, formulas)
  end
end;

structure InStage03 = Exchanges (Stage03);
structure To02 = ToStage02 (Stage02);
structure To00' = ToStage02 (To00);
structure ExchangedInStage02 = Exchanges (To02);
structure ExchangedInStage00 = Exchanges (To00');
val _ = InStage03.rules "Stage03";
val _ = ExchangedInStage02.rules "translation to Stage02";
val _ = ExchangedInStage00.rules "translation to Stage00";
val _ = ListPair.appEq (fn ((name, a), (_, b)) =>
  check ("the kernel of Stage00 accepts: " ^ name) (Kernel.statement (ToStage00.result b) = Stage03.statement a))
  (InStage03.theorems, ExchangedInStage00.theorems);
structure EqualityInStage03 = EqualityProofs (Stage03);
structure EqualityInStage02 = EqualityProofs (To02);
structure EqualityInStage00 = EqualityProofs (To00');
val _ = EqualityInStage03.rules "=, Stage03";
val _ = EqualityInStage03.more "=, Stage03";
val _ = EqualityInStage02.rules "=, translation to Stage02";
val _ = EqualityInStage02.more "=, translation to Stage02";
val _ = ListPair.appEq (fn ((name, a), (_, b)) =>
  check ("=, the kernel of Stage00 accepts: " ^ name) (Kernel.statement (ToStage00.result b) = Stage03.statement a))
  (EqualityInStage03.theorems, EqualityInStage00.theorems);
(* the rules of Stage01 and Stage02 in the kernel of Stage03 *)
structure OldRules' = Proofs (Stage03);
structure OldReplacements = Replacements (Stage03);
val _ = OldRules'.rules "rules of Stage01 in Stage03";
val _ = OldReplacements.rules "rules of Stage02 in Stage03";
val _ = check "a theorem of Stage02 is a theorem of Stage03, with its assumptions"
  (let val a = Stage03.stage02 (Stage02.assume Language.False)
   in Stage03.assumptions a = [Language.False] andalso Stage03.statement a = Language.False end);
val _ = finish ();
