(* theory_chain/Stage04/class_terms_test.ML: proofs with class terms, translated to Stage03, Stage02 and Stage00, and
   wrong steps that must fail. Load after ../Stage03/kernel_test.ML and to_stage03.ML. *)
functor TermProofs (S : STAGE03) =
struct
  local
    structure C = ClassTerms (structure S = S val definitions = [part_definition])
    structure E = EqualityRules (structure S = S val definitions = [])
    open Terms C
    fun use a f = modus_ponens a f
    val [a, b, x, y, z] = List.map Variable ["a", "b", "x", "y", "z"]
    fun is f th = List.null (assumptions th) andalso statement th = f andalso
      List.null (S.assumptions (result th)) andalso S.statement (result th) = translation f
    fun part (s, t) = Defined ("part", [s, t])
    val with_x = Class ("y", In (y, x))                                      (* {y | y in x} *)
    (* (all x p) -> p[t/x] *)
    fun instance t (x, p) = let val h = Forall (x, p) in discharge h (all_elim t (assume h)) end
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
    val results = List.map (fn (name, th) => (name, result th)) theorems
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
        test "a theorem without class terms" (is (Equal (a, a)) (stage03 (E.reflexive "a")));
        test "x = x for a class term" (is (Equal (t, t)) (all_elim t (generalisation "a" (stage03 (E.reflexive "a")))));
        test "an assumption with a class term" (let val th = all_elim t (assume (Forall ("x", In (x, t)))) in assumptions th = [Forall ("x", In (x, t))] andalso statement th = In (t, t) end);
        fails "a free variable of the term that a quantifier captures" (fn () => instance t ("x", Forall ("a", In (x, a))));
        fails "... that a class term captures" (fn () => instance t ("x", In (b, Class ("a", In (x, a)))));
        fails "generalisation over a free variable of a class term in an assumption" (fn () => generalisation "a" (assume (In (t, b))));
        fails "a variable of the translation" (fn () => assume (In (Variable "#1", t)));
        fails "a variable of the translation in a class term" (fn () => assume (In (a, Class ("#1", In (a, a)))));
        fails "another premise" (fn () => use (assume (In (t, a))) (assume (Implies (In (t, b), False))))
      end
  end
end;
structure TermsInStage03 = TermProofs (Stage03);
structure TermsInStage02 = TermProofs (To02);
val _ = TermsInStage03.rules "class terms, Stage03";
val _ = TermsInStage02.rules "class terms, translation to Stage02";
(* down to the kernel of Stage00: only small proofs, since each stage makes them longer *)
structure TermsInStage00 = ClassTerms (structure S = To00' val definitions = []);
val _ =
  let
    open Terms TermsInStage00
    val (x, a) = (Variable "x", Variable "a")
    val {condition, ...} = membership (a, "x", Not (In (x, x)))
    val th = all_elim (Class ("z", In (Variable "z", a))) (assume (Forall ("x", In (a, x))))
    val th = discharge (Forall ("x", In (a, x))) th
    fun accepted name th = check ("class terms, the kernel of Stage00 accepts: " ^ name)
      (Kernel.statement (ToStage00.result (result th)) = translation (statement th))
  in accepted "an element of a class term" condition; accepted "a variable that becomes a class term" th end;
val _ = finish ();
