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

  (* a number for each formula: formulas with different numbers are different, so most of them need no longer comparison *)
  fun mix (a, b) = Word.xorb (Word.+ (Word.* (a, 0w31), 0w7), b)
  fun name x = CharVector.foldl (fn (c, h) => mix (h, Word.fromInt (Char.ord c))) 0w1 x
  fun digest p =
    case p of
      False => 0w3
    | In (s, t) => mix (digest_term s, mix (0w5, digest_term t))
    | Implies (q, r) => mix (digest q, mix (0w11, digest r))
    | Forall (x, q) => mix (name x, mix (0w13, digest q))
    | Defined (d, ts) => List.foldl (fn (t, h) => mix (h, digest_term t)) (name d) ts
  and digest_term t = case t of Variable x => name x | Class (x, p) => mix (name x, mix (0w17, digest p))

  fun by premises goal =
    let
      val table = ref [] : (word * formula * int) list ref
      fun number p =
        let val h = digest p
        in case List.find (fn (h', a, _) => h' = h andalso a = p) (!table) of
             SOME (_, _, n) => n
           | NONE => let val n = List.length (!table) in table := (h, p, n) :: !table; n end end
      fun prop p = case p of
          False => Bottom | Implies (q, r) => let val q = prop q in To (q, prop r) end | _ => Atom (number p)
      val goal' = prop goal
      val premises = List.map (fn th => (th, prop (statement th))) premises
      val atoms = Vector.fromList (List.rev (List.map #2 (!table)))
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

      (* First the short way: what follows by using implications whose premises are known, and by "and" and "or". Most steps are
         like this, and then no case must be distinguished. A proof is only made when it is needed for the goal: facts has functions
         that make the theorems *)
      fun once make =
        let val made = ref NONE
        in fn () => case !made of SOME th => th | NONE => let val th = make () in made := SOME th; th end end
      val facts : (unit -> theorem) option array = Array.array (Vector.length atoms, NONE)
      (* the implications among what is known, also those with a premise that is not known *)
      val implications = ref [] : (prop * (unit -> theorem)) list ref
      fun known_implication p' = Option.map #2 (List.find (fn (q, _) => q = p') (!implications))
      (* a proof of the formula, if it follows at once from the facts *)
      fun at_once (p, p') =
        case (p, p') of
          (_, Atom n) => Array.sub (facts, n)
        | (Implies (Implies (q, Implies (r, _)), _), To (To (q', To (r', Bottom)), Bottom)) =>                           (* and *)
            (case (at_once (q, q'), at_once (r, r')) of
               (SOME one, SOME two) => SOME (once (fn () => Rules.and_intro (one ()) (two ()))) | _ => known_implication p')
        | (_, To (_, Bottom)) => known_implication p'
        | (Implies (Implies (q, _), r), To (To (q', Bottom), r')) =>                                                   (* or *)
            (case known_implication p' of SOME th => SOME th | NONE => case at_once (q, q') of
               SOME th => SOME (once (fn () => Rules.or_left (th ()) r))
             | NONE => Option.map (fn th => once (fn () => Rules.or_right q (th ()))) (at_once (r, r')))
        | (Implies (q, r), To (Bottom, _)) => SOME (fn () => discharge q (Rules.anything r (assume q)))
        | (Implies (q, r), To (_, r')) =>
            (case known_implication p' of
               SOME th => SOME th | NONE => Option.map (fn th => once (fn () => discharge q (th ()))) (at_once (r, r')))
        | _ => NONE
      (* learn: the formulas that follow from the theorem now are among the facts; the rest is returned *)
      fun learn (p, p', th) =
        case (p, p') of
          (_, Atom n) => (if isSome (Array.sub (facts, n)) then () else Array.update (facts, n, SOME th); [])
        | (Implies (Implies (q, Implies (r, _)), _), To (To (q', To (r', Bottom)), Bottom)) =>
            learn (q, q', once (fn () => Rules.and_left (th ()))) @ learn (r, r', once (fn () => Rules.and_right (th ())))
        | (Implies (q, r), To (q', r')) =>
            (case at_once (q, q') of SOME h => learn (r, r', once (fn () => use (h ()) (th ())))
             | NONE => (if isSome (known_implication p') then () else implications := (p', th) :: !implications; [(p, p', th)]))
        | _ => [(p, p', th)]
      fun known () = Array.foldl (fn (SOME _, n) => n + 1 | (NONE, n) => n) (List.length (!implications)) facts
      fun rounds premises last =
        let val rest = List.concat (List.map learn premises)
        in case at_once (goal, goal') of
             SOME th => SOME (th ())
           | NONE => let val now = known () in if now = last andalso List.length rest = List.length premises then NONE else rounds rest now end end
    in case rounds (List.map (fn (th, p') => (statement th, p', fn () => th)) premises) ~1 of SOME th => th | NONE => solve () end
end;
