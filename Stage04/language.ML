(* theory_chain/Stage04/language.ML: formulas with class terms {x | p}. Load after ../Stage00/kernel.ML. Trusted: the
   kernel of Stage04 uses this whole file.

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

  (* all variables of p, from left to right, and then those in xs. The list xs is only extended, never copied: large terms *)
  fun variables_and p xs =
    case p of
      False => xs
    | In (s, t) => term_variables_and s (term_variables_and t xs)
    | Implies (p, q) => variables_and p (variables_and q xs)
    | Forall (x, p) => x :: variables_and p xs
    | Defined (_, ts) => List.foldr (fn (t, xs) => term_variables_and t xs) xs ts
  and term_variables_and (Variable x) xs = x :: xs
    | term_variables_and (Class (x, p)) xs = x :: variables_and p xs
  fun variables p = variables_and p []
  fun variables_of_term t = term_variables_and t []

  fun user x = if String.isPrefix "#" x then raise Fail (x ^ " is a variable of the translation") else x
  (* p, if it has no variable of the translation *)
  fun checked p = (List.app (ignore o user) (variables p); p)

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
  fun And (p, q) = Not (Implies (p, Not q))
  fun Or (p, q) = Implies (Not p, q)
  fun Iff (p, q) = And (Implies (p, q), Implies (q, p))
  fun Exists (x, p) = Not (Forall (x, Not p))
  fun Equal (s, t) = Defined ("=", [s, t])
  (* t is an element of some class *)
  fun Set t = let val y = L.other_than (variables_of_term t) in Exists (y, In (t, Variable y)) end
end;
