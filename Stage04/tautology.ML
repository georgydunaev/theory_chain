(* theory_chain/Stage04/tautology.ML: propositional steps in Stage04. Load after rules.ML. Untrusted: each step is made by S. *)
functor Tautologies (S : STAGE04) :
sig
  (* by premises p: p, if it follows from the premises by propositional logic alone. Atoms are all formulas other than falsity
     and implications. Two formulas are the same atom only if they are equal, also in the names of bound variables *)
  val by : S.theorem list -> Terms.formula -> S.theorem
end =
struct
  open Terms S
  structure Rules = TermRules (S)
  fun use a f = modus_ponens a f

  fun value env p =                                       (* SOME true, SOME false, or NONE if it is not decided by env *)
    case p of
      False => SOME false
    | Implies (p, q) =>
        (case (value env p, value env q) of
           (SOME false, _) => SOME true | (_, SOME true) => SOME true
         | (SOME true, SOME false) => SOME false | _ => NONE)
    | _ => Option.map #2 (List.find (fn (a, _) => a = p) env)
  (* the theorem p or (not p), from the atoms with their values as assumptions *)
  fun proof env p =
    case p of
      False => discharge False (assume False)
    | Implies (q, r) =>
        if value env q = SOME false then discharge q (Rules.anything r (use (assume q) (proof env q)))
        else if value env r = SOME true then discharge q (proof env r)
        else discharge p (use (use (proof env q) (assume p)) (proof env r))
    | _ => if value env p = SOME true then assume p else assume (Not p)
  fun undecided env p =
    case p of
      False => []
    | Implies (q, r) => undecided env q @ undecided env r
    | _ => if value env p = NONE then [p] else []

  fun by premises goal =
    let
      val statements = List.map statement premises
      fun closed env = value env goal = SOME true orelse List.exists (fn p => value env p = SOME false) statements
      fun solve env =
        if value env goal = SOME true then proof env goal else
        case List.find (fn th => value env (statement th) = SOME false) premises of
          SOME th => Rules.anything goal (use th (proof env (statement th)))
        | NONE =>
          let
            val atoms = List.concat (List.map (undecided env) (goal :: List.filter (fn p => value env p = NONE) statements))
            (* first an atom for which one of the two values is impossible *)
            val a = case List.find (fn a => closed ((a, true) :: env) orelse closed ((a, false) :: env)) atoms of
                SOME a => a
              | NONE => (case atoms of a :: _ => a | [] => raise Fail "by: the formula does not follow from the premises")
            val (yes, no) = (solve ((a, true) :: env), solve ((a, false) :: env))
            val h = assume (Not goal)
            val not_a = discharge a (use yes h)
          in use (discharge (Not goal) (use (use not_a (discharge (Not a) no)) h)) (double_negation goal) end
    in solve [] end
end;
