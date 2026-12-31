(* theory_chain/Stage04/equality.ML: replacement and the rules for "=" for formulas with class terms. Load after rules.ML
   and ../Stage03/equality.ML. Untrusted: each step is made by S, and the laws for variables by Before.

   Before is the stage before S. definitions: the theorems of Kernel.define for the names in which something is replaced.
   A law for new variables is proved in Before; then terms are put for these variables. *)
structure NewNames =
struct
  open Terms
  (* the first k of the names v0, v1, v2, ... that are not in ts. [WHY] For k = 1 this is L.other_than of all variables in ts. But that goes
     through the list of all variables once for each name, and these terms are large. Here all is done on one way through ts *)
  fun new_names k ts =
    let
      val limit = 200
      val used = Array.array (limit, false)
      fun digits (x, i, n) = if i = size x then n else
        let val c = String.sub (x, i) in if Char.isDigit c then digits (x, i + 1, 10 * n + ord c - ord #"0") else limit end
      (* names as v07 are never made, so v0 is the only one that may begin with a zero *)
      fun mark x =
        if size x > 1 andalso size x < 5 andalso String.sub (x, 0) = #"v" andalso (size x = 2 orelse String.sub (x, 1) <> #"0") then
          let val n = digits (x, 1, 0) in if n < limit then Array.update (used, n, true) else () end
        else ()
      fun formula p = case p of False => () | In (s, t) => (term s; term t) | Implies (p, q) => (formula p; formula q)
        | Forall (x, p) => (mark x; formula p) | Defined (_, ts) => List.app term ts
      and term (Variable x) = mark x | term (Class (x, p)) = (mark x; formula p)
      fun find (0, _) = [] | find (k, n) = if n = limit then raise Fail "new_names" else
        if Array.sub (used, n) then find (k, n + 1) else ("v" ^ Int.toString n) :: find (k - 1, n + 1)
    in List.app term ts; find (k, 0) end
end;

functor TermEquality (structure Before : STAGE03 structure S : STAGE04 where type stage03 = Before.theorem
                      val definitions : Kernel.theorem list) :
sig
  val sides : S.theorem -> Terms.term * Terms.term                          (* s and t, from a theorem (s = t) *)
  val reflexive : Terms.term -> S.theorem                                   (* (t = t) *)
  val symmetric : S.theorem -> S.theorem                                    (* from (s = t): (t = s) *)
  val transitive : S.theorem -> S.theorem -> S.theorem                      (* from (r = s) and (s = t): (r = t) *)
  (* from (all k ((k in s) iff (k in t))): (s = t), if k is not free in s and t *)
  val from_elements : S.theorem -> S.theorem
  (* from (s = t): (all k ((k in s) iff (k in t))), if k is not free in s and t *)
  val elements : Terms.variable -> S.theorem -> S.theorem

  (* premises: theorems (s = t) and (q iff r). Each may be used in both directions, any number of times, also inside class
     terms. If a premise is used inside (all x ...) or {x | ...}, x must not be free in the assumptions of this premise. *)
  (* (p, p'): (p iff p'), if p' is p with some terms and formulas replaced by the premises. Bound variables may have other
     names in p' *)
  val equivalent : S.theorem list -> Terms.formula * Terms.formula -> S.theorem
  (* (t, t'): (t = t'), in the same way. So from (p iff q) follows ({x | p} = {x | q}) *)
  val equal : S.theorem list -> Terms.term * Terms.term -> S.theorem
  (* from p: p', for the same p' as in equivalent *)
  val replace : S.theorem list -> S.theorem -> Terms.formula -> S.theorem
  (* y (x, p): ({x | p} = {y | p[y/x]}), if y is not free in {x | p} and y is free for x in p *)
  val renamed_class : Terms.variable -> Terms.variable * Terms.formula -> S.theorem
  (* from (all x p): p[t/x]. If t is not free for x in p, the bound variables of p get new names first *)
  val put : Terms.term -> S.theorem -> S.theorem
  (* p with new names for those of its bound variables that are free in the term. All other names stay, so a large formula is
     changed only where this is necessary *)
  val with_new_names : Terms.term -> Terms.formula -> Terms.formula
end =
struct
  structure Rules = TermRules (S)
  structure E = EqualityRules (structure S = Before val definitions = definitions)
  open Terms S Rules
  fun use a f = modus_ponens a f
  fun sides e = case statement e of Defined ("=", [s, t]) => (s, t) | _ => raise Fail "equality: a premise of another form"

  (* law makes a theorem of Before from new variables, one for each term; the result has the terms ts for them.
     names: other variables that the new ones must differ from *)
  fun at_terms names ts law =
    let val xs = NewNames.new_names (List.length ts) (List.map Variable names @ ts)
    in List.foldl (fn (t, th) => all_elim t th) (List.foldr (fn (x, th) => generalisation x th) (stage03 (law xs)) xs) ts end
  fun two f [x, y] = f (x, y)
    | two _ _ = raise Fail "two"
  fun same k (x, y) = L.Forall (k, L.Iff (L.In (k, x), L.In (k, y)))

  fun reflexive t = at_terms [] [t] (fn xs => E.reflexive (List.hd xs))
  fun symmetric e =
    let val (s, t) = sides e
    in use e (at_terms [] [s, t] (two (fn (x, y) => Before.discharge (Equality.Equal (x, y)) (E.symmetric (Before.assume (Equality.Equal (x, y))))))) end
  fun from_elements e =
    case statement e of
      Forall (k, Implies (Implies (Implies (In (_, s), In (_, t)), _), _)) =>
        use e (at_terms [k] [s, t] (two (fn xy => Before.discharge (same k xy) (E.from_elements (Before.assume (same k xy))))))
    | _ => raise Fail "from_elements: a premise of another form"

  fun transitive one two =
    let
      val ((r, s), (s', t)) = (sides one, sides two)
      fun law [x, y, z] =
            let val (h, k) = (Equality.Equal (x, y), Equality.Equal (y, z))
            in Before.discharge h (Before.discharge k (E.transitive (Before.assume h) (Before.assume k))) end
        | law _ = raise Fail "transitive"
    in if s = s' then use two (use one (at_terms [] [r, s, t] law)) else raise Fail "transitive: another term in the middle" end
  fun renamed_class y (x, p) =
    let
      val q = if free_for (Variable y, x, p) then substitute (Variable y, x, p)
              else raise Fail "renamed_class: the new variable is not free for the old one"
      val (old, new) = (membership (Variable y, x, p), membership (Variable y, y, q))
      fun step (from : {set : theorem, condition : theorem, back : theorem}, to : {set : theorem, condition : theorem, back : theorem}) =
        case statement (#set from) of
          Implies (inside, _) =>
            let val h = assume inside in discharge inside (use (use h (#condition from)) (use (use h (#set from)) (#back to))) end
        | _ => raise Fail "renamed_class"
    in from_elements (generalisation y (and_intro (step (old, new)) (step (new, old)))) end

  (* ---- (p -> p') and (p' -> p) from the premises ---- *)
  fun turned (th, th') = (th', th)
  fun itself p = let val th = discharge p (assume p) in (th, th) end
  fun follow one two = case statement one of
      Implies (p, _) => discharge p (use (use (assume p) one) two) | _ => raise Fail "follow"
  fun chain (one, one') (two, two') = (follow one two, follow two' one')
  fun halves e = (and_left e, and_right e)
  (* (q -> r) -> (q' -> r'), from (q' -> q) and (r -> r') *)
  fun composed (q, r) back there = discharge (Implies (q, r)) (follow (follow back (assume (Implies (q, r)))) there)
  (* from (all x p): (all y p[y/x]) *)
  fun renamed y (x, p) = let val h = Forall (x, p) in discharge h (generalisation y (all_elim (Variable y) (assume h))) end
  (* a new name for the bound variable, y: both directions *)
  fun with_name y (x, p) = (renamed y (x, p), renamed x (y, substitute (Variable y, x, p)))
  fun quantified x p th =
    let val h = Forall (x, p) in discharge h (generalisation x (use (all_elim (Variable x) (assume h)) th)) end

  (* the premise for this pair, in one of the two directions *)
  fun find premises pair other =
    case List.find (fn th => statement th = pair) premises of
      SOME th => SOME (th, false)
    | NONE => Option.map (fn th => (th, true)) (List.find (fn th => statement th = other) premises)

  (* one name for two bound variables: x, if possible, because the premises may be about x *)
  fun common (x, p) (x', p') =
    if not (free x (Forall (x', p'))) andalso free_for (Variable x, x', p') then x
    else hd (NewNames.new_names 1 [Class (x, p), Class (x', p')])

  fun both premises (p, p') =
    if p = p' then itself p else
    case find premises (Iff (p, p')) (Iff (p', p)) of
      SOME (e, false) => halves e
    | SOME (e, true) => turned (halves e)
    | NONE =>
      (case (p, p') of
         (Implies (q, r), Implies (q', r')) =>
           let val ((q1, q2), (r1, r2)) = (both premises (q, q'), both premises (r, r'))
           in (composed (q, r) q2 r1, composed (q', r') q1 r2) end
       | (Forall (x, q), Forall (x', q')) =>
           if x <> x' then
             let val y = common (x, q) (x', q')
                 fun named (x, q) = Forall (y, substitute (Variable y, x, q))
             in chain (chain (with_name y (x, q)) (both premises (named (x, q), named (x', q')))) (turned (with_name y (x', q'))) end
           else
           let val (there, back) = both premises (q, q') in (quantified x q there, quantified x q' back) end
       | (In (s, t), In (s', t')) => atom premises (two L.In) ([s, t], [s', t'])
       | (Defined (d, ts), Defined (d', ts')) =>
           if d = d' andalso List.length ts = List.length ts' then atom premises (fn xs => L.Defined (d, xs)) (ts, ts')
           else raise Fail "replacement: another name"
       | _ => raise Fail "replacement: the second formula does not come from the first one by the premises")

  (* make: from variables to the atom. The arguments are replaced one after the other. done: the new ones, in reverse *)
  and atom premises make (ts, ts') =
    let
      fun one (done, t, t', after) =
        let
          val e = equal premises (t, t')
          fun law (t, t') = at_terms [] (t :: t' :: List.revAppend (done, after))
            (fn x :: x' :: xs =>
                  let
                    fun at x = make (List.take (xs, List.length done) @ x :: List.drop (xs, List.length done))
                    val h = Equality.Equal (x, x')
                  in Before.discharge h (E.exchange (Before.assume h) (at x, at x')) end
              | _ => raise Fail "atom")
        in (use e (law (t, t')), use (symmetric e) (law (t', t))) end
      fun steps done (t :: ts) (t' :: ts') found =
            steps (t' :: done) ts ts' (if t = t' then found else one (done, t, t', ts) :: found)
        | steps _ _ _ found = List.rev found
    in case steps [] ts ts' [] of
         first :: rest => List.foldl (fn (next, th) => chain th next) first rest
       | [] => raise Fail "atom: nothing is replaced"
    end

  and equal premises (t, t') =
    if t = t' then reflexive t else
    case find premises (Equal (t, t')) (Equal (t', t)) of
      SOME (e, false) => e
    | SOME (e, true) => symmetric e
    | NONE =>
      (case (t, t') of
         (Class (x, p), Class (x', p')) =>
           if x <> x' then
             let val y = common (x, p) (x', p')
                 fun named (x, p) = Class (y, substitute (Variable y, x, p))
             in transitive (transitive (renamed_class y (x, p)) (equal premises (named (x, p), named (x', p'))))
                           (symmetric (renamed_class y (x', p'))) end
           else
           let
             val k = hd (NewNames.new_names 1 [Class (x, p), Class (x, p')])
             val (law, law') = (halves (class_term (k, x, p)), halves (class_term (k, x, p')))
             val set = Exists (k, In (Variable x, Variable k))
             val (there, back) = both premises (p, p')
             fun right (p, th) =
               let val h = assume (And (set, p)) in discharge (And (set, p)) (and_intro (and_left h) (use (and_right h) th)) end
             val (one, one') = chain (chain law (right (p, there), right (p', back))) (turned law')
           in from_elements (generalisation x (and_intro one one')) end
       | _ => raise Fail "replacement: the second term does not come from the first one by the premises")

  fun equivalent premises pp = let val (there, back) = both premises pp in and_intro there back end
  fun replace premises a p' = use a (#1 (both premises (statement a, p')))

  fun elements k e =
    let val (s, t) = sides e
        val x = Variable k
        val _ = if free_in_term k s orelse free_in_term k t then raise Fail "elements: the variable is free in a term" else ()
        (* proved without the assumptions of e: k may be free there *)
        val h = Equal (s, t)
    in use e (discharge h (generalisation k (equivalent [assume h] (In (x, s), In (x, t))))) end

  fun with_new_names t p =
    let
      val avoid = List.filter (fn x => free_in_term x t) (variables_of_term t)
      fun bound avoid (x, p) =
        if not (List.exists (fn y => y = x) avoid) then (x, formula avoid p) else
        let val z = L.other_than (x :: avoid @ variables p) in (z, substitute (Variable z, x, formula (z :: avoid) p)) end
      and formula avoid p =
        case p of
          False => False
        | In (s, t) => In (term avoid s, term avoid t)
        | Implies (p, q) => Implies (formula avoid p, formula avoid q)
        | Forall xp => Forall (bound avoid xp)
        | Defined (d, ts) => Defined (d, List.map (term avoid) ts)
      and term avoid t = case t of Variable _ => t | Class xp => Class (bound avoid xp)
    in formula avoid p end
  fun put t a = case statement a of
      Forall (x, p) =>
        if free_for (t, x, p) then all_elim t a
        else all_elim t (replace [] a (Forall (x, with_new_names t p)))
    | _ => raise Fail "put: not a formula (all x p)"
end;
