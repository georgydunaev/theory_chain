(* theory_chain/Stage04/kernel_test.ML: right steps that must succeed and wrong steps that must fail, in the kernel of
   Stage04 and in the translations to Stage03, Stage02 and Stage00. Load after ../Stage03/kernel_test.ML, kernel.ML,
   rules.ML, equality.ML, named_terms.ML, to_stage03.ML and
   without_names.ML. *)
(* reflexive: (x = x) for the variable a, in the stage before. translated: the result of the translation is right *)
functor TermProofs (structure C : STAGE04 val reflexive : C.stage03 val assumed : C.stage03 val translated : C.theorem -> bool) =
struct
  local
    structure Rules = TermRules (C)
    open Terms C Rules
    fun use a f = modus_ponens a f
    val [a, b, x, y, z] = List.map Variable ["a", "b", "x", "y", "z"]
    fun is f th = List.null (assumptions th) andalso statement th = f andalso translated th
    fun part (s, t) = Defined ("part", [s, t])
    val with_x = Class ("y", In (y, x))                                      (* {y | y in x} *)
    fun instance t (x, p) = instantiation (t, x, p)          (* (all x p) -> p[t/x] *)
    fun instances t p = (t, p, Implies (Forall ("x", p), substitute (t, "x", p)))
    val t = Class ("z", In (z, a))
    val russell = Class ("x", Not (In (x, x)))
    val no_set =         (* the class of all sets that are not their own elements is not a set *)
      let
        val {condition, back, ...} = membership (russell, "x", Not (In (x, x)))
        val h = In (russell, russell)
        val not_inside = discharge h (use (assume h) (use (assume h) condition))
        val set = Set russell
      in discharge set (use (use not_inside (use (assume set) back)) not_inside) end
    val cases = [("a variable that becomes a class term", instances t (In (x, b))),
      ("... on the right", instances t (In (b, x))), ("... on both sides", instances t (In (x, x))),
      ("... inside a class term", instances t (In (b, with_x))),
      ("... inside and beside a class term", instances t (In (with_x, x))),
      ("... beside and inside a class term", instances t (In (x, with_x))),
      ("... under a quantifier with the bound variable of the term", instances t (Forall ("z", Implies (In (z, x), In (x, z))))),
      ("... in two class terms", instances t (In (with_x, with_x))),
      ("... under quantifiers and connectives", instances t (Forall ("y", Implies (In (y, x), Not (Forall ("x", In (x, y))))))),
      ("... in a defined name", instances t (Implies (part (x, b), part (with_x, x)))),
      ("... in an equality", instances t (Equal (x, x))),
      ("a class term with a class term", instances (Class ("z", In (t, z))) (In (with_x, b))),
      ("the names v0, v1, v2", instances (Class ("v0", In (Variable "v0", Variable "v1"))) (Forall ("v2", In (x, Variable "v2"))))]
  in
    val theorems = List.map (fn (name, (t, p, _)) => (name, instance t ("x", p))) cases @
      [("the class of Russell is not a set", no_set)]
    val formulas = List.map (fn (_, (_, _, f)) => f) cases @ [Not (Set russell)]
    fun rules system =
      let
        fun test name ok = check (system ^ ": " ^ name) ok
        fun fails name f = test (name ^ " is refused") (refused f)
        val p = Not (In (x, b))
        fun law t =
          let val {set, condition, back} = membership (t, "x", p)
              val (inside, at_t) = (In (t, Class ("x", p)), substitute (t, "x", p))
          in is (Implies (inside, Set t)) set andalso is (Implies (inside, at_t)) condition andalso
             is (Implies (Set t, Implies (at_t, inside))) back end
      in
        ListPair.appEq (fn ((name, th), f) => test name (is f th)) (theorems, formulas);
        test "the elements of a class term, for a variable" (law a andalso law x andalso law (Variable "v0"));
        test "the elements of a class term, for a class term" (law t);
        test "a theorem without class terms" (is (Equal (a, a)) (stage03 reflexive));
        test "x = x for a class term" (is (Equal (t, t)) (all_elim t (generalisation "a" (stage03 reflexive))));
        test "an assumption with a class term" (let val th = all_elim t (assume (Forall ("x", In (x, t)))) in assumptions th = [Forall ("x", In (x, t))] andalso statement th = In (t, t) end);
        fails "a free variable of the term that a quantifier captures" (fn () => instance t ("x", Forall ("a", In (x, a))));
        fails "... that a class term captures" (fn () => instance t ("x", In (b, Class ("a", In (x, a)))));
        fails "generalisation over a free variable of a class term in an assumption" (fn () => generalisation "a" (assume (In (t, b))));
        fails "a variable of the translation" (fn () => assume (In (Variable "#1", t)));
        fails "a variable of the translation in a class term" (fn () => assume (In (a, Class ("#1", In (a, a)))));
        test "the law of class terms, for a variable" (is (Iff (In (x, Class ("x", p)), And (Exists ("k", In (x, Variable "k")), p))) (class_term ("k", "x", p)));
        test "... with the bound variable in the condition" (is (Iff (In (b, Class ("b", p)), And (Exists ("x", In (b, x)), p))) (class_term ("x", "b", p)));
        test "double negation with a class term" (is (Implies (Not (Not (In (t, b))), In (t, b))) (double_negation (In (t, b))));
        test "generalisation over a variable that is bound in the assumption" (is (Implies (In (t, b), Forall ("z", In (t, b)))) (discharge (In (t, b)) (generalisation "z" (assume (In (t, b))))));
        fails "the law of class terms with the element as the bound variable" (fn () => class_term ("x", "x", p));
        fails "a theorem of the stage before that has assumptions" (fn () => stage03 assumed);
        fails "a variable of the translation in a discharged formula" (fn () => discharge (In (Variable "#", a)) (assume p));
        fails "... as a bound variable" (fn () => generalisation "#" (assume p));
        fails "... in the law of class terms" (fn () => class_term ("#", "x", p));
        fails "... in a term" (fn () => instantiation (Variable "#1", "x", In (x, b)));
        fails "... in a double negation" (fn () => double_negation (In (a, Variable "#2")));
        fails "generalisation over a free variable of an assumption" (fn () => generalisation "x" (assume p));
        fails "modus ponens with no implication" (fn () => use (assume p) (assume (In (t, a))));
        fails "another premise" (fn () => use (assume (In (t, a))) (assume (Implies (In (t, b), False))))
      end
  end
end;

(* replacement and the rules for "=" *)
functor ReplacedTerms (structure Before : STAGE03 structure C : STAGE04 where type stage03 = Before.theorem
                       val translated : C.theorem -> bool) =
struct
  structure Q = TermEquality (structure Before = Before structure S = C val definitions = [part_definition])
  structure Rules = TermRules (C)
  local
    open Terms C
    val [a, b, x, y, z] = List.map Variable ["a", "b", "x", "y", "z"]
    fun is g f th = List.all (fn p => List.exists (fn q => q = p) g) (assumptions th) andalso statement th = f andalso translated th
    fun part (s, t) = Defined ("part", [s, t])
    val (p, q) = (In (x, a), Not (Not (In (x, a))))
    (* (p iff q), without assumptions *)
    val premise = Rules.and_intro (discharge p (discharge (Not p) (modus_ponens (assume p) (assume (Not p))))) (double_negation p)
    val (s, t, r) = (Class ("x", p), Class ("x", q), Class ("z", In (z, b)))
    val (st, tr) = (Equal (s, t), Equal (t, r))
    fun same k (s, t) = Forall (k, Iff (In (Variable k, s), In (Variable k, t)))
  in
    fun rules system =
      let
        fun test name ok = check (system ^ ": " ^ name) ok
        fun fails name f = test (name ^ " is refused") (refused f)
        fun replaced name premises g (p, p') = test ("replacement " ^ name) (is g (Iff (p, p')) (Q.equivalent premises (p, p')))
        val xy = assume (Equal (x, y))
      in
        test "t = t" (is [] (Equal (t, t)) (Q.reflexive t));
        test "from s = t: t = s" (is [st] (Equal (t, s)) (Q.symmetric (assume st)));
        test "transitive" (is [st, tr] (Equal (s, r)) (Q.transitive (assume st) (assume tr)));
        test "equal classes have the same elements" (is [st] (same "x" (s, t)) (Q.elements "x" (assume st)));
        test "classes with the same elements are equal" (is [same "x" (s, r)] (Equal (s, r)) (Q.from_elements (assume (same "x" (s, r)))));
        test "equivalent conditions give equal classes" (is [] st (Q.equal [premise] (s, t)));
        test "another bound variable of a class term" (is [] (Equal (s, Class ("y", In (y, a)))) (Q.renamed_class "y" ("x", p)));
        replaced "of a formula, under a quantifier and in a class term" [premise] []
          (Forall ("x", Implies (p, In (s, b))), Forall ("x", Implies (q, In (t, b))));
        replaced "of one occurrence of two" [premise] [] (Implies (p, p), Implies (p, q));
        replaced "of a term, on both sides of an atom" [assume st] [st] (In (s, s), In (t, t));
        replaced "in the other direction" [assume st] [st] (In (t, a), In (s, a));
        replaced "in a defined name" [assume st] [st] (part (s, s), part (t, s));
        replaced "in an equality" [assume st, assume tr] [st, tr] (Equal (s, t), Equal (t, r));
        replaced "of a variable, in a class term" [xy] [Equal (x, y)] (In (a, Class ("z", In (z, x))), In (a, Class ("z", In (z, y))));
        replaced "of a variable by a term, with v0 as a bound variable" [assume (Equal (x, t))] [Equal (x, t)]
          (Forall ("v0", In (Variable "v0", x)), Forall ("v0", In (Variable "v0", t)));
        test "a formula and an equality" (is [st, In (s, b)] (In (t, b)) (Q.replace [assume st] (assume (In (s, b))) (In (t, b))));
        replaced "of nothing but the names of bound variables" [] []
          (Forall ("x", Not (Forall ("y", In (x, y)))), Forall ("y", Not (Forall ("x", In (y, x)))));
        replaced "with other bound variables of class terms" [premise] [] (In (s, b), In (Class ("y", Not (Not (In (y, a)))), b));
        test "a term that is not free for the variable: new names first"
          (let val th = Q.put a (assume (Forall ("x", Forall ("a", In (x, a)))))
           in statement th <> Forall ("a", In (a, a)) andalso is [Forall ("x", Forall ("a", In (x, a)))] (Forall ("z", In (a, z))) (Q.replace [] th (Forall ("z", In (a, z)))) end);
        fails "another name that captures a variable" (fn () => Q.equivalent [] (Forall ("x", In (x, a)), Forall ("a", In (a, a))));
        fails "replacement under a quantifier that binds a variable of the assumption" (fn () => Q.equivalent [xy] (Forall ("y", In (x, y)), Forall ("y", In (y, y))));
        fails "... in a class term" (fn () => Q.equal [xy] (Class ("y", In (x, y)), Class ("y", In (y, y))));
        fails "replacement without a premise" (fn () => Q.equivalent [] (In (s, b), In (r, b)));
        fails "replacement in a name without its definition" (fn () => Q.equivalent [assume st] (Defined ("other", [s]), Defined ("other", [t])));
        fails "another name" (fn () => Q.equivalent [assume st] (part (s, a), Equal (t, a)));
        fails "elements, with a variable that is free in the term" (fn () => Q.elements "a" (assume st));
        fails "from_elements, with a variable that is free in the term" (fn () => Q.from_elements (assume (same "a" (s, r))));
        fails "a new bound variable that is free in the class term" (fn () => Q.renamed_class "a" ("x", p));
        fails "transitive with another term in the middle" (fn () => Q.transitive (assume st) (assume st))
      end
  end
end;

(* propositional steps, the derived rules for "or" and "exists", and names for terms *)
functor NamesOfTerms (structure Before : STAGE03 structure C : STAGE04 where type stage03 = Before.theorem
                      val translated : C.theorem -> bool) =
struct
  structure N = NamedTerms (structure Before = Before structure S = C val definitions = [part_definition])
  structure Rules = TermRules (C)
  structure T = Tautologies (C)
  local
    open Terms C Names Rules
    val [a, b, x, y, z] = List.map Variable ["a", "b", "x", "y", "z"]
    fun is g f th = List.all (fn p => List.exists (fn q => q = p) g) (assumptions th) andalso statement th = f andalso translated th
    val t = Class ("z", In (z, a))
    val (p, q) = (In (t, a), In (t, b))
    fun sets (s, t) r = Implies (Set s, Implies (Set t, r))
  in
    fun rules system =
      let
        fun test name ok = check (system ^ ": " ^ name) ok
        fun fails name f = test (name ^ " is refused") (refused f)
        fun turned (p, q) = discharge p (or_right q (assume p))
      in
        test "(p or q) gives (q or p)" (is [Or (p, q)] (Or (q, p))
          (or_elim (assume (Or (p, q))) (turned (p, q)) (discharge q (or_left (assume q) p))));
        test "a propositional step" (is [Implies (p, q), Or (p, Not (Set a))] (Implies (Set a, And (q, p)))
          (T.by [assume (Implies (p, q)), assume (Or (p, Not (Set a)))] (Implies (Set a, And (q, p)))));
        test "a tautology" (is [] (Implies (Implies (Implies (p, q), p), p)) (T.by [] (Implies (Implies (Implies (p, q), p), p))));
        fails "a formula that does not follow" (fn () => T.by [assume (Implies (p, q))] p);
        test "exists, with a class term" (is [] (Implies (p, Exists ("x", In (x, a)))) (discharge p (exists_intro (t, "x", In (x, a)) (assume p))));
        test "take such an x" (is [Exists ("x", And (In (x, t), p))] p (exists_elim (assume (Exists ("x", And (In (x, t), p)))) (and_right (assume (And (In (x, t), p))))));
        fails "take such an x, with x in the result" (fn () => exists_elim (assume (Exists ("x", In (x, t)))) (assume (In (x, t))));
        test "the elements of {a, t}" (is [] (Iff (In (x, Pair (a, t)), And (Set x, Or (Equal (x, a), Equal (x, t))))) (N.member (x, Pair (a, t))));
        test "the elements of the union, for a class term" (is [] (Iff (In (t, Union (a, b)), And (Set t, Or (p, q)))) (N.member (t, Union (a, b))));
        test "an element of The, with new names" (case statement (N.member (y, Class ("x", Exists ("y", In (y, x))))) of
          Implies (Implies (Implies (In (s, c), _), _), _) => s = y andalso c = Class ("x", Exists ("y", In (y, x))) | _ => false);
        test "nothing is in the empty class" (is [] (Not (In (t, EmptyClass))) (N.not_in_empty t));
        test "the empty class is a set" (is [] (Set EmptyClass) N.empty_is_set);
        test "an element is a set" (is [p] (Set t) (N.element_is_set (assume p)));
        test "{a, b} is a set" (is [] (sets (a, b) (Set (Pair (a, b)))) (N.pair_is_set (a, b)));
        test "{t, x} is a set, with bound variables of the axiom" (is [] (sets (t, Variable "p") (Set (Pair (t, Variable "p")))) (N.pair_is_set (t, Variable "p")));
        test "(a, t) is a set" (is [] (sets (a, t) (Set (Ordered (a, t)))) (N.ordered_is_set (a, t)));
        test "f(a) = b" (let
            val f = Variable "f"
            val pair = And (Set (Variable "v0"), In (Ordered (a, Variable "v0"), f))
            val (one, two) = (And (Set b, In (Ordered (a, b), f)), Forall ("v0", Implies (pair, Equal (Variable "v0", b))))
          in is [one, two] (Equal (Value (f, a), b)) (N.the_only (b, "v0", pair) (assume one) (assume two)) end);
        fails "the only y that contains y" (fn () => N.the_only (y, "y", In (y, a)) (assume (In (y, a))) (assume (Forall ("y", Implies (In (y, a), Equal (y, y))))));
        fails "the only y without the second premise" (fn () => N.the_only (b, "y", In (y, a)) (assume (In (b, a))) (assume (In (b, a))))
      end
  end
end;
structure InStage04 = TermProofs (structure C = Stage04
  structure E = EqualityRules (structure S = Stage03 val definitions = [])
  val reflexive = E.reflexive "a"
  val assumed = Stage03.assume (Language.In ("a", "a"))
  fun translated _ = true);
structure ReplacedInStage04 = ReplacedTerms (structure Before = Stage03 structure C = Stage04 fun translated _ = true);
structure NamesInStage04 = NamesOfTerms (structure Before = Stage03 structure C = Stage04 fun translated _ = true);
functor Translated (S : STAGE03) =
struct
  structure C = ClassTerms (structure S = S val definitions = [part_definition])
  structure E = EqualityRules (structure S = S val definitions = [])
  fun right_formula th = S.statement (C.result th) = Translation.translation (C.statement th)
  structure Replaced = ReplacedTerms (structure Before = S structure C = C val translated = right_formula)
  structure Named = NamesOfTerms (structure Before = S structure C = C val translated = right_formula)
  structure Proofs = TermProofs (structure C = C
    val reflexive = E.reflexive "a"
    val assumed = S.assume (Language.In ("a", "a"))
    fun translated th = List.null (S.assumptions (C.result th)) andalso right_formula th)
end;
structure TermsInStage03 = Translated (Stage03);
structure TermsInStage02 = Translated (To02);
val _ = InStage04.rules "Stage04";
val _ = TermsInStage03.Proofs.rules "Stage04, translation to Stage03";
val _ = TermsInStage02.Proofs.rules "Stage04, translation to Stage02";
val _ = ReplacedInStage04.rules "Stage04, =";
val _ = TermsInStage03.Replaced.rules "Stage04, =, translation to Stage03";
val _ = NamesInStage04.rules "Stage04, names";
val _ = TermsInStage03.Named.rules "Stage04, names, translation to Stage03";
(* without defined names: in Stage04, and then also without class terms, in Stage03 *)
functor Nameless (K : STAGE04 where type stage03 = Stage03.theorem) =
struct
  structure Before = Stage03WithoutNames (Stage03)
  structure C = Stage04WithoutNames (structure S = Stage03 structure Before = Before structure K = K)
  structure E = EqualityRules (structure S = Before val definitions = [])
  fun right_formula th =
    let
      open Terms
      fun nameless p = case p of
          Defined _ => false | Implies (p, q) => nameless p andalso nameless q | Forall (_, p) => nameless p
        | In (s, t) => nameless_term s andalso nameless_term t | False => true
      and nameless_term (Class (_, p)) = nameless p | nameless_term _ = true
      val p = K.statement (C.result th)
    in p = C.translation (C.statement th) andalso List.all nameless (p :: K.assumptions (C.result th)) end
  structure Proofs = TermProofs (structure C = C
    val reflexive = E.reflexive "a"
    val assumed = Before.assume (Language.In ("a", "a"))
    val translated = right_formula)
  structure Replaced = ReplacedTerms (structure Before = Before structure C = C val translated = right_formula)
  structure Named = NamesOfTerms (structure Before = Before structure C = C val translated = right_formula)
  fun rules system =
    let
      open Terms
      val (s, t) = (Class ("x", In (Variable "x", Variable "a")), Class ("y", In (Variable "y", Variable "a")))
      val detour = Replaced.Q.replace [Replaced.Q.renamed_class "y" ("x", In (Variable "x", Variable "a"))]
                     (C.assume (In (s, Variable "b"))) (In (t, Variable "b"))
    in
      Proofs.rules system; Replaced.rules (system ^ ", ="); Named.rules (system ^ ", names");
      check (system ^ ": a formula without names, proved with =, is its own translation")
        (K.statement (C.result detour) = In (t, Variable "b"));
      check (system ^ ": a variable of the templates is refused") (refused (fn () => C.assume (In (Variable "@=.1", s))))
    end
end;
structure NamelessInStage04 = Nameless (Stage04);
structure NamelessInStage03 = Nameless (ClassTerms (structure S = Stage03 val definitions = []));
val _ = NamelessInStage04.rules "Stage04 without names";
val _ = NamelessInStage03.rules "Stage04 without names, translation to Stage03";
(* down to the kernel of Stage00: only small proofs, since each stage makes them longer *)
structure TermsInStage00 = ClassTerms (structure S = To00' val definitions = []);
val _ =
  let
    open Terms TermsInStage00
    val (x, a) = (Variable "x", Variable "a")
    fun accepted name th = check ("Stage04, the kernel of Stage00 accepts: " ^ name)
      (Kernel.statement (ToStage00.result (result th)) = Translation.translation (statement th))
  in accepted "the law of class terms" (class_term ("k", "x", Not (In (x, x))));
     accepted "a variable that becomes a class term" (instantiation (Class ("z", In (Variable "z", a)), "x", In (a, x))) end;
val _ = finish ();
