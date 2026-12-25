(* theory_chain/Stage02/without_definitions_test.ML: proofs with defined names, in the kernel of Stage00 and without the
   names. Load after without_definitions.ML and ../Stage01/kernel_test.ML (check, refused, finish). *)
functor NamedProofs (K : KERNEL) =
struct
  local
    open Language K
    fun use a f = modus_ponens a f
    fun all_elim t a =
      case statement a of Forall (x, p) => use a (instantiation (t, x, p)) | _ => raise Fail "all_elim"
    fun syllogism ab bc =                                  (* from (a -> b) and (b -> c): (a -> c) *)
      case (statement ab, statement bc) of
        (Implies (a, b), Implies (_, c)) => use ab (use (use bc (weakening (Implies (b, c), a))) (frege (a, b, c)))
      | _ => raise Fail "syllogism"
    fun identity p = let val q = Implies (p, p) in use (weakening (p, p)) (use (weakening (p, q)) (frege (p, q, p))) end
    (* from (p iff q): (q -> p). (p iff q) is ((f -> (g -> _|_)) -> _|_), and (not g) gives (f -> (not g)) *)
    fun iff_right e =
      case statement e of
        Implies (Implies (f, Implies (g, False)), False) =>
          use (syllogism (weakening (Not g, f)) e) (double_negation g)
      | _ => raise Fail "iff_right"
    fun iff_left e =                                       (* (not f) gives (f -> (not g)) *)
      case statement e of
        Implies (Implies (f, Implies (g, False)), False) =>
          let val lifted = use (use (weakening (False, g)) (weakening (Implies (False, Not g), f))) (frege (f, False, Not g))
          in use (syllogism lifted e) (double_negation f) end
      | _ => raise Fail "iff_left"
  in
    fun sub (a, b) = Defined ("t.sub", [a, b])
    fun element a = Defined ("t.element", [a])
    val inside = Implies (In ("x", "a"), In ("x", "b"))
    val sub_definition = define ("t.sub", ["a", "b"], Forall ("x", inside))
    (* a definition that uses another name, twice, with a parameter in a quantifier of the same name as one of sub *)
    val same_definition = define ("t.same", ["b", "a"], And (sub ("a", "b"), sub ("b", "a")))
    val element_definition = define ("t.element", ["x"], Exists ("y", In ("x", "y")))
    val chain_definition = define ("t.chain", ["a"], Forall ("b", Implies (sub ("a", "b"), Forall ("a", Implies (sub ("b", "a"), sub ("a", "a"))))))
    val theorems =
      [("the definition of sub", sub_definition), ("the definition of same", same_definition),
       ("the definition of element", element_definition), ("the definition of chain", chain_definition),
       (* the template is not captured: x is a quantified variable in the definition of sub, y in that of element *)
       ("a variable that the definition of sub quantifies", all_elim "x" (all_elim "x" (generalisation "a" (generalisation "b" (identity (sub ("a", "b"))))))),
       ("a variable that the definition of element quantifies", instantiation ("y", "x", Not (element "x"))),
       ("axiom 5 with a name", quantified_implication ("x", sub ("a", "b"), In ("x", "a"))),
       ("a class of all sets with a defined property", comprehension ("a", "x", sub ("x", "x"))),
       ("(all a sub (a, a))", generalisation "a" (use (generalisation "x" (identity (In ("x", "a")))) (iff_right (all_elim "a" (all_elim "a" sub_definition)))))]
    (* a formula without names, proved with a name: from sub (a, a) and the definition *)
    val with_detour = generalisation "a" (use (all_elim "a" (#2 (List.last theorems))) (iff_left (all_elim "a" (all_elim "a" sub_definition))))
    fun wrong system =
      let fun fails name f = check (system ^ ": " ^ name ^ " is refused") (refused f) in
        fails "a second definition" (fn () => define ("t.sub", [], False));
        fails "a definition with another free variable" (fn () => define ("t.1", ["a"], In ("a", "b")));
        fails "a definition with a repeated parameter" (fn () => define ("t.2", ["a", "a"], False));
        fails "a definition by itself" (fn () => define ("t.3", ["a"], Not (Defined ("t.3", ["a"]))));
        fails "a definition with a wrong number of variables" (fn () => define ("t.4", ["a"], Defined ("t.sub", ["a"])));
        fails "a capture" (fn () => instantiation ("y", "x", Forall ("y", sub ("x", "y"))));
        fails "axiom 5 for a variable of a name" (fn () => quantified_implication ("a", sub ("a", "b"), False));
        fails "modus ponens with another premise" (fn () => modus_ponens (identity (sub ("a", "b"))) (identity (sub ("a", "b"))))
      end
  end
end;

structure WithNames = NamedProofs (Kernel);
structure WithoutNames = NamedProofs (WithoutDefinitions);
val _ = WithNames.wrong "Stage00";
val _ = WithoutNames.wrong "without definitions";
val _ = ListPair.appEq (fn ((name, a), (_, b)) =>
  let
    open Language
    fun plain p = case p of Defined _ => false | Implies (q, r) => plain q andalso plain r | Forall (_, q) => plain q | _ => true
    val p = Kernel.statement (WithoutDefinitions.result b)
  in check ("the kernel of Stage00 accepts without the names: " ^ name)
       (Kernel.statement a = WithoutDefinitions.statement b andalso plain p andalso p = WithoutDefinitions.translation (Kernel.statement a)) end)
  (WithNames.theorems, WithoutNames.theorems);
val _ = check "a formula without names, proved with a name, is its own translation"
  (Kernel.statement (WithoutDefinitions.result WithoutNames.with_detour) = Kernel.statement WithNames.with_detour andalso
   Kernel.statement WithNames.with_detour = let open Language in Forall ("a", Forall ("x", Implies (In ("x", "a"), In ("x", "a")))) end);
val _ = check "the quantified variables of a template are new"
  (let open Language in
     case WithoutDefinitions.translation (WithNames.element "y") of
       Implies (Forall (z, Implies (In (y, z'), False)), False) => y = "y" andalso z = z' andalso String.isPrefix "#" z
     | _ => false end);
val _ = check "a variable that is kept for the templates is refused"
  (refused (fn () => WithoutDefinitions.weakening (Language.In ("#1", "x"), Language.False)));
val _ = finish ();
