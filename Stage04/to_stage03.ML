(* theory_chain/Stage04/to_stage03.ML: proofs with class terms as proofs in Stage03. Load after kernel.ML and
   ../Stage03/equality.ML. Untrusted: the result is a theorem of the kernel S. *)

(* the formulas of Stage04 as formulas without class terms *)
structure Translation =
struct
  open Terms
  (* the class c is {x | p}: (all x ((x in c) iff ((x is a set) and p))), where p is a formula without class terms *)
  fun is_set x = L.Exists ("#", L.In (x, "#"))
  fun is_class (c, x, p) = L.Forall (x, L.Iff (L.In (x, c), L.And (is_set x, p)))
  fun place n = "#" ^ Int.toString n

  (* An atom with class terms: "there is a class #1 that is the first term, and ... #1 ...", and so on for the other terms.
     The n-th argument always gets the name #n, so the translation does not depend on the names of the variables.
     atom: from the variables to the atom; vs: the variables of the arguments before ts, in reverse. *)
  fun arguments atom ts vs =
    case ts of
      [] => atom (List.rev vs)
    | Variable x :: ts => arguments atom ts (x :: vs)
    | Class (x, p) :: ts =>
        let val c = place (List.length vs + 1)
        in L.Exists (c, L.And (is_class (c, user x, translation p), arguments atom ts (c :: vs))) end
  and translation p =
    let fun checked t = (case t of Variable x => ignore (user x) | _ => (); t) in
      case p of
        False => L.False
      | In (s, t) => arguments member [checked s, checked t] []
      | Implies (p, q) => L.Implies (translation p, translation q)
      | Forall (x, p) => L.Forall (user x, translation p)
      | Defined (d, ts) => arguments (fn vs => L.Defined (d, vs)) (List.map checked ts) []
    end
  and member [a, b] = L.In (a, b)
    | member _ = raise Fail "member"
end;

(* ClassTerms has the rules of Stage04. Here a theorem is a list of assumptions, a formula, and a theorem of S: their
   translation. The proof follows THEOREM.md. definitions: the theorems of Kernel.define for the names that get class
   terms as parameters. *)
functor ClassTerms (structure S : STAGE03 val definitions : Kernel.theorem list) :
sig
  include STAGE04 where type stage03 = S.theorem
  val result : theorem -> S.theorem                              (* the translation *)
end =
struct
  open Translation
  type stage03 = S.theorem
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
  fun stage03 th =
    if List.null (S.assumptions th) then theorem [] (plain (S.statement th)) th else raise Fail "stage03: the theorem has assumptions"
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

  fun instantiation (t, x, p) = let val h = Forall (x, p) in discharge h (all_elim t (assume h)) end

  (* ---- the law of class terms ---- *)
  fun class_term (k, x, p) =
    let
      val _ = if k = x then raise Fail "class_term: the bound variable is the element" else ()
      val q = translation p
      val (inside, set) = (In (Variable x, Class (x, p)), Exists (k, In (Variable x, Variable k)))
      val right = And (set, p)
      (* (exists # (x in #)) and (exists k (x in k)) *)
      val (short, long) =
        let val (there, back) = R.renaming k ("#", L.Not (L.In (x, "#")))
        in replace (there, back) (is_set x, translation set) end
      val (n, body) = case translation inside of
          L.Implies (L.Forall (n, L.Implies (b, _)), _) => (n, b) | _ => raise Fail "class_term"
      val h = S.assume body
      val from_body = use (R.and_right h) (R.iff_left (R.all_elim x (R.and_left h)))       (* x is a set, and p *)
      val there = R.exists_elim (S.assume (translation inside)) (R.and_intro (use (R.and_left from_body) short) (R.and_right from_body))
      val c = L.other_than (k :: x :: variables p)
      val is_c = S.assume (is_class (c, x, q))
      val g = S.assume (translation right)
      val in_c = use (R.and_intro (use (R.and_left g) long) (R.and_right g)) (R.iff_right (R.all_elim x is_c))
      val back = R.exists_elim (class_exists (c, x, q)) (R.exists_intro (c, n, body) (R.and_intro is_c in_c))
    in theorem [] (Iff (inside, right)) (R.iff_intro (S.discharge (translation inside) there) (S.discharge (translation right) back)) end
end;
