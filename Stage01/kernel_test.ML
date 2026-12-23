(* theory_chain/Stage01/kernel_test.ML: right steps that must succeed and wrong steps that must fail. Each rule is
   tested in the kernel of Stage01 and in the translation to Stage00. Load after to_stage00.ML. *)
val failed = ref 0;
fun check name ok = if ok then print ("ok    " ^ name ^ "\n") else (failed := !failed + 1; print ("WRONG " ^ name ^ "\n"));
fun finish () =
  if !failed = 0 then print "KERNEL_TEST_PASSED\n" else (print "KERNEL_TEST_FAILED\n"; OS.Process.exit OS.Process.failure);
fun refused f = (ignore (f ()); false) handle Fail _ => true;

functor Proofs (S : STAGE01) =
struct
  local open Language S in
    val (p, q, r) = (In ("x", "y"), In ("y", "z"), In ("z", "z"))
    fun use a f = modus_ponens a f
    val identity = discharge p (assume p)
    val unused = discharge q (assume p)
    val swap =       (* (p -> (q -> r)) -> (q -> (p -> r)) *)
      let val h = Implies (p, Implies (q, r))
      in discharge h (discharge q (discharge p (use (assume q) (use (assume p) (assume h))))) end
    (* (all x (p -> q)) -> ((all x p) -> (all x q)): generalisation with assumptions *)
    val distribute =
      let
        val (h, k) = (Forall ("x", Implies (p, q)), Forall ("x", p))
        fun at_x a = case statement a of
            Forall (x, b) => use a (stage00 (Kernel.instantiation (x, x, b))) | _ => raise Fail "at_x"
      in discharge h (discharge k (generalisation "x" (use (at_x (assume k)) (at_x (assume h))))) end
    (* a theorem that generalises x, used in a proof with an assumption in which x is free *)
    val beside_assumption = discharge p (use (assume p) (use (generalisation "x" identity)
      (stage00 (Kernel.weakening (Forall ("x", Implies (p, p)), p)))))
    val theorems = [("p -> p", identity), ("the order of premises", swap), ("all and ->", distribute),
                    ("a generalised theorem beside an assumption", beside_assumption)]
    val formulas = [Implies (p, p),
      Implies (Implies (p, Implies (q, r)), Implies (q, Implies (p, r))),
      Implies (Forall ("x", Implies (p, q)), Implies (Forall ("x", p), Forall ("x", q))),
      Implies (p, Forall ("x", Implies (p, p)))]
    fun rules system =
      let fun test name ok = check (system ^ ": " ^ name) ok in
        test "an assumption is remembered" (assumptions (assume p) = [p] andalso statement (assume p) = p);
        test "discharge removes only its assumption"
          (let val a = discharge p (use (assume p) (assume (Implies (p, q)))) in assumptions a = [Implies (p, q)] andalso statement a = Implies (p, q) end);
        test "discharge of another formula keeps the assumption" (assumptions unused = [p] andalso statement unused = Implies (q, p));
        test "assumptions of both premises, without repetitions"
          (let val h = Implies (p, Implies (p, q)) in assumptions (use (assume p) (use (assume p) (assume h))) = [p, h] end);
        test "a theorem of Stage00 has no assumptions" (List.null (assumptions (stage00 (Kernel.weakening (p, q)))));
        test "generalisation over a variable that is free in an assumption is refused"
          (refused (fn () => generalisation "x" (assume p)) andalso refused (fn () => generalisation "x" (use (assume p) (assume (Implies (p, q))))));
        test "generalisation over a variable that is bound in the assumption is allowed"
          (statement (generalisation "x" (assume (Forall ("x", p)))) = Forall ("x", Forall ("x", p)));
        test "modus ponens with another premise is refused" (refused (fn () => use (assume q) (assume (Implies (p, q)))));
        test "modus ponens without an implication is refused" (refused (fn () => use (assume p) (assume p)));
        ListPair.appEq (fn ((name, a), f) => test name (List.null (assumptions a) andalso statement a = f)) (theorems, formulas)
      end
  end
end;

structure InStage01 = Proofs (Stage01);
structure InStage00 = Proofs (ToStage00);
val _ = InStage01.rules "Stage01";
val _ = InStage00.rules "translation";
val _ = ListPair.appEq (fn ((name, a), (_, b)) =>
  check ("the kernel of Stage00 accepts: " ^ name) (Kernel.statement (ToStage00.result b) = Stage01.statement a))
  (InStage01.theorems, InStage00.theorems);
val _ = check "a proof with assumptions is no theorem of Stage00" (refused (fn () => ToStage00.result (ToStage00.assume Language.False)));
val _ = finish ();
