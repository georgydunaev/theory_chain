(* theory_chain/Stage00/kernel_test.ML: right steps that must succeed and wrong steps that must fail. *)
local
  open Language Kernel
  val failed = ref 0
  fun check name ok = if ok then print ("ok    " ^ name ^ "\n") else (failed := !failed + 1; print ("WRONG " ^ name ^ "\n"))
  fun refused f = (ignore (f ()); false) handle Fail _ => true
  val p = In ("x", "y")
  (* p -> p *)
  val identity =
    let val q = Implies (p, p)
    in modus_ponens (weakening (p, p)) (modus_ponens (weakening (p, q)) (frege (p, q, p))) end
in
  val _ = check "p -> p is proved" (statement identity = Implies (p, p))
  val _ = check "(all k (x in k))[y/x] = (all k (y in k))"
    (statement (instantiation ("y", "x", Forall ("k", In ("x", "k")))) =
     Implies (Forall ("x", Forall ("k", In ("x", "k"))), Forall ("k", In ("y", "k"))))
  val _ = check "(all x p)[y/x] is unchanged, y is free for x"
    (free_for ("y", "x", Forall ("x", p)) andalso substitute ("y", "x", Forall ("x", p)) = Forall ("x", p))
  val _ = check "y is free for x if x does not occur under (all y ...)"
    (free_for ("y", "x", Implies (In ("x", "x"), Forall ("y", In ("y", "z")))))
  val _ = check "capture by (all y ...) is refused"
    (refused (fn () => instantiation ("y", "x", Forall ("y", In ("x", "y")))))
  val _ = check "capture deep inside is refused"
    (refused (fn () => instantiation ("y", "x", Implies (p, Forall ("k", Forall ("y", Implies (In ("k", "y"), In ("x", "k"))))))))
  val _ = check "x free in the premise is refused"
    (refused (fn () => quantified_implication ("x", In ("x", "y"), p)))
  val _ = check "x bound in the premise is allowed"
    (not (refused (fn () => quantified_implication ("x", Forall ("x", p), p))))
  val _ = check "modus ponens with another premise is refused"
    (refused (fn () => modus_ponens (weakening (p, p)) (weakening (p, p))))
  val _ = check "comprehension: the class in its own condition is refused"
    (refused (fn () => comprehension ("a", "x", Not (In ("x", "a")))))
  val _ = check "comprehension: the class as its own element is refused"
    (refused (fn () => comprehension ("x", "x", p)))
  val _ = check "Set and Same use a variable of their own"
    (not (free "v0" (Set "x")) andalso free "v0" (Set "v0") andalso
     free "v0" (Same ("v0", "v1")) andalso free "v1" (Same ("v0", "v1")))
  val _ = List.app (fn (n, th) => check (n ^ " is closed")
      (List.all (fn x => not (free x (statement th))) ["a", "b", "c", "e", "p", "x", "v0", "v1", "v2"]))
    [("extensionality", extensionality), ("pairing", pairing), ("empty_set", empty_set)]
  val _ = check "a definition gives its equivalence"
    (statement (define ("sub", ["a", "b"], Forall ("x", Implies (In ("x", "a"), In ("x", "b"))))) =
     Forall ("a", Forall ("b", Iff (Defined ("sub", ["a", "b"]), Forall ("x", Implies (In ("x", "a"), In ("x", "b")))))))
  val _ = check "a second definition of a name is refused" (refused (fn () => define ("sub", [], False)))
  val _ = check "a definition with another free variable is refused" (refused (fn () => define ("d1", ["a"], In ("a", "b"))))
  val _ = check "a definition with a repeated parameter is refused" (refused (fn () => define ("d2", ["a", "a"], False)))
  val _ = check "a definition by itself is refused" (refused (fn () => define ("d3", ["a"], Not (Defined ("d3", ["a"])))))
  val _ = check "a definition with a wrong number of arguments is refused"
    (refused (fn () => define ("d4", ["a"], Defined ("sub", ["a"]))))
  val _ = check "arguments of a defined name are free variables"
    (free "x" (Defined ("sub", ["x", "y"])) andalso
     substitute ("z", "x", Defined ("sub", ["x", "y"])) = Defined ("sub", ["z", "y"]) andalso
     refused (fn () => instantiation ("y", "x", Forall ("y", Defined ("sub", ["x", "y"])))) andalso
     refused (fn () => quantified_implication ("x", Defined ("sub", ["x", "y"]), p)))
  val _ = if !failed = 0 then print "KERNEL_TEST_PASSED\n"
    else (print "KERNEL_TEST_FAILED\n"; OS.Process.exit OS.Process.failure)
end;
