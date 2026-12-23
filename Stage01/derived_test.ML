(* theory_chain/Stage01/derived_test.ML: each rule of derived.ML, with the right result and with wrong premises, in
   the kernel of Stage01 and in the translation to Stage00. Load after kernel_test.ML and derived.ML. *)
functor DerivedProofs (S : STAGE01) =
struct
  local open Language S structure R = Derived (S) open R in
    val (p, q, r) = (In ("x", "y"), In ("y", "z"), In ("z", "z"))
    val (ap, aq) = (assume p, assume q)
    fun within g h = List.all (fn p => List.exists (fn q => q = p) h) g
    fun is (g, f) a = within (assumptions a) g andalso within g (assumptions a) andalso statement a = f
    val pq = Implies (p, q)
    val from_p = modus_ponens ap (assume pq)                                (* p, (p -> q) |- q *)
    val every = Forall ("x", pq)
    val from_every = modus_ponens ap (all_elim "x" (assume every))          (* p, (all x (p -> q)) |- q *)
    val both = discharge (And (p, q)) (let val c = assume (And (p, q)) in and_intro (and_right c) (and_left c) end)
    val either = discharge (Or (p, q)) (or_elim (assume (Or (p, q))) (or_right q ap) (or_left aq p))
    val some = Exists ("x", p)
    (* (exists x (p and q)) -> ((exists x p) and q): x is not free in q *)
    val out =
      let val h = Exists ("x", And (p, q)) val c = assume (And (p, q))
      in discharge h (exists_elim (assume h) (and_intro (exists_intro ("x", "x", p) (and_left c)) (and_right c))) end
    (* (exists x (all y (x in y))) -> (all y (exists x (x in y))) *)
    val order =
      let val (h, k) = (Exists ("x", Forall ("y", p)), Forall ("y", p))
      in discharge h (generalisation "y" (exists_elim (assume h) (exists_intro ("x", "x", p) (all_elim "y" (assume k))))) end
    val theorems = [("(p and q) -> (q and p)", both), ("(p or q) -> (q or p)", either), ("exists and a constant part", out), ("exists before all", order)]
    val formulas = [Implies (And (p, q), And (q, p)), Implies (Or (p, q), Or (q, p)),
      Implies (Exists ("x", And (p, q)), And (some, q)),
      Implies (Exists ("x", Forall ("y", p)), Forall ("y", some))]
    fun rules system =
      let fun test name ok = check (system ^ ": " ^ name) ok in
        test "cut" (is ([p, pq], q) (cut ap from_p));
        test "contradiction" (is ([Not (Not p)], p) (contradiction p (not_elim (assume (Not p)) (assume (Not (Not p))))));
        test "anything" (is ([False], q) (anything q (assume False)));
        test "and" (is ([q, p], And (p, q)) (and_intro ap aq) andalso is ([And (p, q)], p) (and_left (assume (And (p, q))))
          andalso is ([And (p, q)], q) (and_right (assume (And (p, q)))));
        test "or" (is ([p], Or (p, q)) (or_left ap q) andalso is ([q], Or (p, q)) (or_right p aq));
        test "iff" (let val (a, b) = (assume (Implies (p, q)), assume (Implies (q, p))) val e = iff_intro a b
                    in statement e = Iff (p, q) andalso statement (iff_left e) = Implies (p, q) andalso statement (iff_right e) = Implies (q, p) end);
        test "exists" (is ([In ("t", "y")], some) (exists_intro ("t", "x", p) (assume (In ("t", "y")))) andalso
          is ([some, every], q) (exists_elim (assume some) from_every));
        test "or_elim with two different results is refused" (refused (fn () => or_elim (assume (Or (p, q))) ap aq));
        test "a premise of another form is refused" (List.all (fn f => refused (fn () => f ap))
          [and_left, and_right, all_elim "x", fn a => or_elim a a a, fn a => exists_elim a a]);
        test "exists_intro of another formula is refused" (refused (fn () => exists_intro ("t", "x", p) ap));
        (* (all y (y in y)) does not give (exists x (all y (x in y))) *)
        test "exists_intro with a capture is refused"
          (refused (fn () => exists_intro ("y", "x", Forall ("y", p)) (assume (Forall ("y", In ("y", "y"))))));
        test "exists_elim: the variable in the result is refused" (refused (fn () => exists_elim (assume some) ap));
        test "exists_elim: the variable in another assumption is refused"
          (refused (fn () => exists_elim (assume some) from_p));
        test "renaming" (let val (there, back) = renaming "t" ("x", p) val (a, b) = (Forall ("x", p), Forall ("t", In ("t", "y")))
          in is ([], Implies (a, b)) there andalso is ([], Implies (b, a)) back end);
        test "renaming to the same name" (let val (there, back) = renaming "x" ("x", p) in List.all (is ([], Implies (Forall ("x", p), Forall ("x", p)))) [there, back] end);
        test "renaming to a name that is free in the formula is refused" (refused (fn () => renaming "y" ("x", p)));
        test "renaming with a capture is refused" (refused (fn () => renaming "u" ("x", Forall ("u", In ("x", "u")))));
        ListPair.appEq (fn ((name, a), f) => test name (is ([], f) a)) (theorems, formulas)
      end
  end
end;

structure DerivedInStage01 = DerivedProofs (Stage01);
structure DerivedInStage00 = DerivedProofs (ToStage00);
val _ = DerivedInStage01.rules "derived, Stage01";
val _ = DerivedInStage00.rules "derived, translation";
val _ = ListPair.appEq (fn ((name, a), (_, b)) =>
  check ("the kernel of Stage00 accepts: " ^ name) (Kernel.statement (ToStage00.result b) = Stage01.statement a))
  (DerivedInStage01.theorems, DerivedInStage00.theorems);
val _ = finish ();
