(* theory_chain/Stage04/language.ML: formulas with class terms {x | p}, and their translation into the formulas of the
   stages before. Load after ../Stage00/kernel.ML.

   {x | p} is the class of all sets x with p. A term is a variable or a class term, and may stand wherever a variable may
   stand, except after a quantifier. The names that begin with "#" are kept for the translation: a formula with one is
   refused. *)
structure Terms =
struct
  structure L = Language
  type variable = L.variable
  datatype term =
      Variable of variable
    | Class of variable * formula            (* {x | p} *)
  and formula =
      False
    | In of term * term
    | Implies of formula * formula
    | Forall of variable * formula
    | Defined of string * term list

  fun free_in_term x (Variable y) = x = y
    | free_in_term x (Class (y, p)) = y <> x andalso free x p
  and free x p =
    case p of
      False => false
    | In (s, t) => free_in_term x s orelse free_in_term x t
    | Implies (p, q) => free x p orelse free x q
    | Forall (y, p) => y <> x andalso free x p
    | Defined (_, ts) => List.exists (free_in_term x) ts

  (* the term t is free for x in p: no free x in p is inside (all y ...) or {y | ...}, where y is free in t *)
  fun free_for (t, x, p) =
    case p of
      False => true
    | In (r, s) => free_for_in_term (t, x, r) andalso free_for_in_term (t, x, s)
    | Implies (p, q) => free_for (t, x, p) andalso free_for (t, x, q)
    | Forall (y, p) => not (free x (Forall (y, p))) orelse (not (free_in_term y t) andalso free_for (t, x, p))
    | Defined (_, ts) => List.all (fn s => free_for_in_term (t, x, s)) ts
  and free_for_in_term (_, _, Variable _) = true
    | free_for_in_term (t, x, Class (y, p)) = free_for (t, x, Forall (y, p))

  (* p[t/x]. Used only if free_for (t, x, p) *)
  fun substitute (t, x, p) =
    case p of
      False => False
    | In (r, s) => In (substitute_in_term (t, x, r), substitute_in_term (t, x, s))
    | Implies (p, q) => Implies (substitute (t, x, p), substitute (t, x, q))
    | Forall (y, q) => if y = x then p else Forall (y, substitute (t, x, q))
    | Defined (d, ts) => Defined (d, List.map (fn s => substitute_in_term (t, x, s)) ts)
  and substitute_in_term (t, x, s) =
    case s of
      Variable y => if y = x then t else s
    | Class (y, p) => if y = x then s else Class (y, substitute (t, x, p))

  fun variables p =
    case p of
      False => []
    | In (s, t) => variables_of_term s @ variables_of_term t
    | Implies (p, q) => variables p @ variables q
    | Forall (x, p) => x :: variables p
    | Defined (_, ts) => List.concat (List.map variables_of_term ts)
  and variables_of_term (Variable x) = [x]
    | variables_of_term (Class (x, p)) = x :: variables p

  (* ---- the translation ---- *)
  fun user x = if String.isPrefix "#" x then raise Fail (x ^ " is a variable of the translation") else x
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

  (* a formula without class terms *)
  fun plain p =
    case p of
      L.False => False
    | L.In (a, b) => In (Variable a, Variable b)
    | L.Implies (p, q) => Implies (plain p, plain q)
    | L.Forall (x, p) => Forall (x, plain p)
    | L.Defined (d, xs) => Defined (d, List.map Variable xs)

  (* abbreviations *)
  fun Not p = Implies (p, False)
  fun Exists (x, p) = Not (Forall (x, Not p))
  fun Equal (s, t) = Defined ("=", [s, t])
  (* t is an element of some class *)
  fun Set t = let val y = L.other_than (variables_of_term t) in Exists (y, In (t, Variable y)) end
end;
