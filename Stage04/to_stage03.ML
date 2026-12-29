(* theory_chain/Stage04/to_stage03.ML: proofs with class terms as proofs in Stage03. Load after language.ML and
   ../Stage03/equality.ML. Untrusted: the result is a theorem of the kernel S.

   ClassTerms has the rules of Stage01 for the formulas of language.ML, instantiation with a term, and the law of class
   terms. Here a theorem is a list of assumptions, a formula, and a theorem of S: their translation. The proof follows
   THEOREM.md. definitions: the theorems of Kernel.define for the names that get class terms as parameters. *)
functor ClassTerms (structure S : STAGE03 val definitions : Kernel.theorem list) :
sig
  type theorem
  val assumptions : theorem -> Terms.formula list
  val statement : theorem -> Terms.formula
  val result : theorem -> S.theorem                              (* the translation *)

  val stage03 : S.theorem -> theorem                             (* a theorem without class terms *)
  val assume : Terms.formula -> theorem
  val discharge : Terms.formula -> theorem -> theorem
  val modus_ponens : theorem -> theorem -> theorem               (* from p and (p -> q): q *)
  val generalisation : Terms.variable -> theorem -> theorem
  val double_negation : Terms.formula -> theorem                 (* ((not (not p)) -> p) *)
  (* from (all x p): p[t/x], if the term t is free for x in p *)
  val all_elim : Terms.term -> theorem -> theorem
  (* (t, x, p), if t is free for x in p. Without assumptions, for the class {x | p}:
     ((t in {x | p}) -> (t is a set)), ((t in {x | p}) -> p[t/x]), ((t is a set) -> (p[t/x] -> (t in {x | p}))) *)
  val membership : Terms.term * Terms.variable * Terms.formula -> {set : theorem, condition : theorem, back : theorem}
end =
struct
  open Terms
  structure R = Derived (S)
  structure E = EqualityRules (structure S = S val definitions = definitions)
  structure Steps = Steps (S)
  type theorem = {assumptions : formula list, statement : formula, result : S.theorem}
  fun assumptions (a : theorem) = #assumptions a
  fun statement (a : theorem) = #statement a
  fun result (a : theorem) = #result a
  fun use a f = S.modus_ponens a f

  (* every result is compared with the translation; so a mistake in this file is found here *)
  fun theorem g p th : theorem =
    let val allowed = List.map translation g in
      if S.statement th = translation p andalso List.all (fn q => List.exists (fn r => r = q) allowed) (S.assumptions th)
      then {assumptions = g, statement = p, result = th}
      else raise Fail "ClassTerms: the result is not the translation"
    end
  fun join g h = g @ List.filter (fn q => not (List.exists (fn p => p = q) g)) h

  (* ---- the rules of Stage01 ---- *)
  fun stage03 th = theorem (List.map plain (S.assumptions th)) (plain (S.statement th)) th
  fun assume p = theorem [p] p (S.assume (translation p))
  fun discharge p a = theorem (List.filter (fn q => q <> p) (assumptions a)) (Implies (p, statement a)) (S.discharge (translation p) (result a))
  fun modus_ponens a f =
    case statement f of
      Implies (p, q) =>
        if p = statement a then theorem (join (assumptions a) (assumptions f)) q (use (result a) (result f))
        else raise Fail "modus_ponens: another premise"
    | _ => raise Fail "modus_ponens: not an implication"
  fun generalisation x a =
    if List.exists (free x) (assumptions a) then raise Fail ("generalisation: " ^ x ^ " is free in an assumption")
    else theorem (assumptions a) (Forall (x, statement a)) (S.generalisation x (result a))
  fun double_negation p = theorem [] (Implies (Not (Not p), p)) (S.stage00 (Kernel.double_negation (translation p)))

  (* ---- pairs of theorems: (p -> q) and (q -> p) ---- *)
  fun itself p = let val th = S.discharge p (S.assume p) in (th, th) end
  fun follow one two =
    case S.statement one of
      L.Implies (p, _) => S.discharge p (use (use (S.assume p) one) two)
    | _ => raise Fail "follow"
  fun chain (one, one') (two, two') = (follow one two, follow two' one')
  fun replace (there, back) (p, q) = (S.replace there back (p, q), S.replace back there (q, p))

  (* ---- Lemma 1: the class c is {x | p}, for some c. Then this c is the only one ---- *)
  fun class_exists (c, x, p) =
    let
      val comprehension = S.stage00 (Kernel.comprehension (c, x, p))
      (* the kernel has another bound variable in "x is a set" *)
      val set = L.Set x
      val renamed = case set of
          L.Implies (L.Forall (y, q), L.False) => R.renaming "#" (y, q) | _ => raise Fail "class_exists"
      val old = S.statement comprehension
      val new = L.Exists (c, is_class (c, x, p))
    in use comprehension (S.replace (#1 renamed) (#2 renamed) (old, new)) end
  (* from "c is {x | p}" and "d is {x | p}": (c = d) *)
  fun only_one x one two =
    let val (a, b) = (R.all_elim x one, R.all_elim x two)
    in E.from_elements (S.generalisation x (R.iff_intro (follow (R.iff_left a) (R.iff_right b)) (follow (R.iff_left b) (R.iff_right a)))) end

  (* ---- Lemma 2: from the assumption given, "c is {y | q}", for a new variable c, both directions between
          the translation of p, with c for x, and the translation of p[t/x], where t is {y | q} ---- *)
  fun at_class (given, c, t) (x, p) =
    let
      val d = S.assume given
      fun formula p =
        if not (free x p) then itself (translation p) else
        case p of
          False => itself L.False
        | Implies (p, q) =>
            let val (a, b) = (formula p, formula q)
                fun sides (th, _) = case S.statement th of L.Implies (p, q) => (p, q) | _ => raise Fail "at_class"
                val ((p1, p2), (q1, q2)) = (sides a, sides b)
            in (Steps.compose (p1, p2, #2 a) (q1, #1 b), Steps.compose (p2, p1, #1 a) (q2, #2 b)) end
        | Forall (y, p) =>                                     (* y is not free in t, and it is not c *)
            let val (a, b) = formula p
                fun left th = case S.statement th of L.Implies (p, _) => p | _ => raise Fail "at_class"
            in (Steps.quantified y (left a) a, Steps.quantified y (left b) b) end
        | In (s, u) => atom member [s, u] []
        | Defined (e, ts) => atom (fn vs => L.Defined (e, vs)) ts []
      (* the arguments ts, after the variables vs *)
      and atom make ts vs =
        case ts of
          [] => itself (make (List.rev vs))
        | Variable y :: ts =>
            if y <> x then atom make ts (y :: vs) else
            (* ... c ..., and "there is a class n that is t, and ... n ..." *)
            let
              val rest = atom make ts (c :: vs)
              val n = place (List.length vs + 1)
              val (m, m') = (arguments make (List.map at_t ts) (n :: vs), arguments make (List.map at_t ts) (c :: vs))
              val (z, q) = case t of Class (y, q) => (y, translation q) | _ => raise Fail "at_class"
              val body = L.And (is_class (n, z, q), m)
              val h = S.assume body
              (* (n = c). z may be free in m, so this is proved without the assumption h *)
              val same = R.cut (R.and_left h) (only_one z (S.assume (is_class (n, z, q))) d)
              val some = L.Exists (n, body)
              val back = S.discharge some (R.exists_elim (S.assume some) (E.leibniz same (R.and_right h) m'))
              val there = S.discharge m' (R.exists_intro (c, n, body) (R.and_intro d (S.assume m')))
            in chain rest (there, back) end
        | Class (y, p) :: ts =>
            let
              val n = place (List.length vs + 1)
              val old = if y = x then translation p else L.substitute (c, x, translation p)
              val new = if y = x then translation p else translation (substitute (t, x, p))
              val after = arguments make (List.map at_c ts) (n :: vs)
              fun whole (p, m) = L.Exists (n, L.And (is_class (n, y, p), m))
              val inside = if old = new then itself (whole (old, after)) else replace (formula p) (whole (old, after), whole (new, after))
              val rest = atom make ts (n :: vs)
              val after' = arguments make (List.map at_t ts) (n :: vs)
            in if after = after' then inside else chain inside (replace rest (whole (new, after), whole (new, after'))) end
      and at_t s = substitute_in_term (t, x, s)
      and at_c s = substitute_in_term (Variable c, x, s)
    in formula p end

  (* ---- the theorem for the instantiation ---- *)
  fun all_elim t a =
    case statement a of
      Forall (x, p) =>
        if not (free_for (t, x, p)) then raise Fail "all_elim: the term is not free for the variable"
        else theorem (assumptions a) (substitute (t, x, p))
          (case t of
             Variable y => R.all_elim (user y) (result a)
           | Class (y, q) =>
               let
                 val c = L.other_than (x :: variables_of_term t @ variables p @ List.concat (List.map variables (assumptions a)))
                 val q = translation q
                 val given = is_class (c, user y, q)
                 val every = S.assume (translation (statement a))
                 val th = use (R.all_elim c every) (#1 (at_class (given, c, t) (x, p)))
               in use (result a) (S.discharge (S.statement every) (R.exists_elim (class_exists (c, y, q)) th)) end)
    | _ => raise Fail "all_elim: not a formula (all x p)"

  (* ---- the law of class terms: first for a new variable u, then for the term t ---- *)
  fun membership (t, x, p) =
    let
      val _ = if free_for (t, x, p) then () else raise Fail "membership: the term is not free for the variable"
      val v = L.other_than (variables_of_term t)                              (* the bound variable of Set t *)
      val u = L.other_than (v :: x :: variables p @ variables_of_term t)
      val (class, q) = (Class (x, p), translation p)
      val (inside, set, at_u) = (In (Variable u, class), Exists (v, In (Variable u, Variable v)), substitute (Variable u, x, p))
      (* (exists # (u in #)) and (exists v (u in v)) *)
      val (short, long) =
        let val (there, back) = R.renaming v ("#", L.Not (L.In (u, "#")))
        in replace (there, back) (is_set u, translation set) end
      val (n, body) = case translation inside of
          L.Implies (L.Forall (n, L.Implies (b, _)), _) => (n, b) | _ => raise Fail "membership"
      val h = S.assume body
      val from_body = use (R.and_right h) (R.iff_left (R.all_elim u (R.and_left h)))       (* u is a set, and p[u/x] *)
      fun out th = S.discharge (translation inside) (R.exists_elim (S.assume (translation inside)) th)
      val c = L.other_than (u :: x :: variables p)
      val is_c = S.assume (is_class (c, x, q))
      val (is_a_set, holds) = (S.assume (translation set), S.assume (translation at_u))
      val in_c = use (R.and_intro (use is_a_set long) holds) (R.iff_right (R.all_elim u is_c))
      val back = R.exists_elim (class_exists (c, x, q)) (R.exists_intro (c, n, body) (R.and_intro is_c in_c))
      fun for_t p th = all_elim t (generalisation u (theorem [] p th))
    in {set = for_t (Implies (inside, set)) (out (use (R.and_left from_body) short)),
        condition = for_t (Implies (inside, at_u)) (out (R.and_right from_body)),
        back = for_t (Implies (set, Implies (at_u, inside)))
          (S.discharge (translation set) (S.discharge (translation at_u) back))} end
end;
