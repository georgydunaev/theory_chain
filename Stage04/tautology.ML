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

  (* the formulas with numbers for their atoms: comparing numbers is much faster than comparing formulas *)
  datatype prop = Bottom | To of prop * prop | Atom of int

  fun by premises goal =
    let
      val table = ref [] : (formula * int) list ref
      fun number p = case List.find (fn (a, _) => a = p) (!table) of
          SOME (_, n) => n
        | NONE => let val n = List.length (!table) in table := (p, n) :: !table; n end
      fun prop p = case p of
          False => Bottom | Implies (q, r) => let val q = prop q in To (q, prop r) end | _ => Atom (number p)
      val goal' = prop goal
      val premises = List.map (fn th => (th, prop (statement th))) premises
      val atoms = Vector.fromList (List.rev (List.map #1 (!table)))
      val env : bool option array = Array.array (Vector.length atoms, NONE)

      fun value p =                                       (* SOME true, SOME false, or NONE if it is not decided by env *)
        case p of
          Bottom => SOME false
        | To (p, q) =>
            (case value p of
               SOME false => SOME true
             | v => (case value q of SOME true => SOME true | SOME false => (case v of SOME true => SOME false | _ => NONE) | NONE => NONE))
        | Atom n => Array.sub (env, n)
      (* the theorem p or (not p), from the atoms with their values as assumptions *)
      fun proof (p, p') =
        case (p, p') of
          (Implies (q, r), To (q', r')) =>
            if value q' = SOME false then discharge q (Rules.anything r (use (assume q) (proof (q, q'))))
            else if value r' = SOME true then discharge q (proof (r, r'))
            else discharge p (use (use (proof (q, q')) (assume p)) (proof (r, r')))
        | (_, Atom n) => if Array.sub (env, n) = SOME true then assume p else assume (Not p)
        | _ => discharge False (assume False)
      fun undecided p found =
        case p of
          Bottom => found
        | To (q, r) => if value p = NONE then undecided q (undecided r found) else found
        | Atom n => if Array.sub (env, n) = NONE andalso not (List.exists (fn m => m = n) found) then n :: found else found
      fun closed () = value goal' = SOME true orelse List.exists (fn (_, p) => value p = SOME false) premises
      fun with_value n b f = let val () = Array.update (env, n, SOME b) val r = f () in Array.update (env, n, NONE); r end
      fun depends p th = List.exists (fn q => q = p) (assumptions th)

      fun solve () =
        if value goal' = SOME true then proof (goal, goal') else
        case List.find (fn (_, p) => value p = SOME false) premises of
          SOME (th, p) => Rules.anything goal (use th (proof (statement th, p)))
        | NONE =>
          let
            val open_atoms = List.foldr (fn ((_, p), found) => undecided p found) (undecided goal' []) premises
            (* first an atom for which one of the two values is impossible *)
            val n = case List.find (fn n => with_value n true closed orelse with_value n false closed) open_atoms of
                SOME n => n
              | NONE => (case open_atoms of n :: _ => n | [] => raise Fail "by: the formula does not follow from the premises")
            val a = Vector.sub (atoms, n)
            val yes = with_value n true solve
          in
            (* a value that is not used needs no second case *)
            if not (depends a yes) then yes else
            let val no = with_value n false solve in
              if not (depends (Not a) no) then no else
              let
                val h = assume (Not goal)
                val not_a = discharge a (use yes h)
              in use (discharge (Not goal) (use (use not_a (discharge (Not a) no)) h)) (double_negation goal) end
            end
          end
    in solve () end
end;
