(* theory_chain/Stage00/kernel.ML: the kernel of Stage00. Trusted: this whole file. It loads nothing.

   Classical first-order logic with one predicate symbol, "in", and no "=". The only terms are variables.
   Set theory: extensionality, class comprehension, pairing, empty set. Every variable stands for a
   class; a set is a class that is an element of some class.

   Definitions: a new name with parameters abbreviates a formula. The formula uses only names that were
   defined before it, so every defined name can be expanded until none is left. *)

structure Language =
struct
  type variable = string
  datatype formula =
      False                                  (* _|_ *)
    | In of variable * variable              (* (x in y) *)
    | Implies of formula * formula           (* (p -> q) *)
    | Forall of variable * formula           (* (all x p) *)
    | Defined of string * variable list      (* d(x, y, ...), an abbreviation *)

  (* x is free in the formula *)
  fun free x False = false
    | free x (In (a, b)) = a = x orelse b = x
    | free x (Implies (p, q)) = free x p orelse free x q
    | free x (Forall (y, p)) = y <> x andalso free x p
    | free x (Defined (_, xs)) = List.exists (fn y => y = x) xs

  (* FFI (t, x, p): the variable t is free for x in p. No free occurrence of x in p is inside (all t ...). *)
  fun free_for (t, x, False) = true
    | free_for (t, x, In _) = true
    | free_for (t, x, Defined _) = true
    | free_for (t, x, Implies (p, q)) = free_for (t, x, p) andalso free_for (t, x, q)
    | free_for (t, x, Forall (y, p)) =
        not (free x (Forall (y, p))) orelse (y <> t andalso free_for (t, x, p))

  (* p[t/x]: t for the free occurrences of x in p. Used only if free_for (t, x, p). *)
  fun substitute (t, x, p) =
    let fun value a = if a = x then t else a in
      case p of
        False => False
      | In (a, b) => In (value a, value b)
      | Defined (d, xs) => Defined (d, List.map value xs)
      | Implies (q, r) => Implies (substitute (t, x, q), substitute (t, x, r))
      | Forall (y, q) => if y = x then p else Forall (y, substitute (t, x, q))
    end

  (* abbreviations: functions that build formulas, not symbols of the language *)
  fun Not p = Implies (p, False)
  fun And (p, q) = Not (Implies (p, Not q))
  fun Or (p, q) = Implies (Not p, q)
  fun Iff (p, q) = And (Implies (p, q), Implies (q, p))
  fun Exists (x, p) = Not (Forall (x, Not p))

  (* a variable that is different from those in the list *)
  fun other_than xs =
    let fun try n = let val x = "v" ^ Int.toString n in if List.exists (fn y => y = x) xs then try (n + 1) else x end
    in try 0 end
  fun Set x = let val y = other_than [x] in Exists (y, In (x, y)) end
  (* a and b have the same elements *)
  fun Same (a, b) = let val y = other_than [a, b] in Forall (y, Iff (In (y, a), In (y, b))) end
end;

signature KERNEL =
sig
  type theorem
  val statement : theorem -> Language.formula

  (* axioms of logic *)
  val weakening : Language.formula * Language.formula -> theorem                      (* (p -> (q -> p)) *)
  val frege : Language.formula * Language.formula * Language.formula -> theorem       (* ((p -> (q -> r)) -> ((p -> q) -> (p -> r))) *)
  val double_negation : Language.formula -> theorem                                   (* ((not (not p)) -> p) *)
  (* (t, x, p): ((all x p) -> p[t/x]), if t is free for x in p *)
  val instantiation : Language.variable * Language.variable * Language.formula -> theorem
  (* (x, p, q): ((all x (p -> q)) -> (p -> (all x q))), if x is not free in p *)
  val quantified_implication : Language.variable * Language.formula * Language.formula -> theorem

  (* rules *)
  val modus_ponens : theorem -> theorem -> theorem                                    (* from p and (p -> q): q *)
  val generalisation : Language.variable -> theorem -> theorem                        (* from p: (all x p) *)

  (* axioms of set theory *)
  val extensionality : theorem
  (* (a, x, p): there is a class a whose elements are the sets x with p, if a is not x and not free in p *)
  val comprehension : Language.variable * Language.variable * Language.formula -> theorem
  val pairing : theorem
  val empty_set : theorem

  (* define (d, [x, y, ...], p): d(x, y, ...) abbreviates p. Refused if d is defined already, a parameter is
     repeated, p has another free variable, or p uses a name that is not defined yet.
     The theorem is (all x (all y ... (d(x, y, ...) <-> p))). *)
  val define : string * Language.variable list * Language.formula -> theorem
  (* all definitions, the oldest first *)
  val definitions : unit -> (string * Language.variable list * Language.formula) list
end;

structure Kernel :> KERNEL =
struct
  open Language
  datatype theorem = Theorem of formula
  fun statement (Theorem p) = p

  fun weakening (p, q) = Theorem (Implies (p, Implies (q, p)))
  fun frege (p, q, r) =
    Theorem (Implies (Implies (p, Implies (q, r)), Implies (Implies (p, q), Implies (p, r))))
  fun double_negation p = Theorem (Implies (Not (Not p), p))
  fun instantiation (t, x, p) =
    if free_for (t, x, p) then Theorem (Implies (Forall (x, p), substitute (t, x, p)))
    else raise Fail ("instantiation: " ^ t ^ " is not free for " ^ x)
  fun quantified_implication (x, p, q) =
    if free x p then raise Fail ("quantified_implication: " ^ x ^ " is free in the premise")
    else Theorem (Implies (Forall (x, Implies (p, q)), Implies (p, Forall (x, q))))

  fun modus_ponens (Theorem p) (Theorem (Implies (p', q))) =
        if p = p' then Theorem q else raise Fail "modus_ponens: another premise"
    | modus_ponens _ _ = raise Fail "modus_ponens: not an implication"
  fun generalisation x (Theorem p) = Theorem (Forall (x, p))

  (* classes with the same elements are elements of the same classes *)
  val extensionality =
    Theorem (Forall ("a", Forall ("b", Implies (Same ("a", "b"),
      Forall ("c", Implies (In ("a", "c"), In ("b", "c")))))))
  fun comprehension (a, x, p) =
    if a = x orelse free a p then raise Fail ("comprehension: " ^ a ^ " occurs in the condition")
    else Theorem (Exists (a, Forall (x, Iff (In (x, a), And (Set x, p)))))
  (* for sets a and b there is a set whose elements are a and b *)
  val pairing =
    Theorem (Forall ("a", Forall ("b", Implies (Set "a", Implies (Set "b",
      Exists ("p", And (Set "p", Forall ("x", Iff (In ("x", "p"), Or (Same ("x", "a"), Same ("x", "b")))))))))))
  (* there is a set without elements *)
  val empty_set = Theorem (Exists ("e", And (Set "e", Forall ("x", Not (In ("x", "e"))))))

  val table : (string * variable list * formula) list ref = ref []
  fun definitions () = List.rev (!table)
  fun arity d = Option.map (fn (_, xs, _) => List.length xs) (List.find (fn (e, _, _) => e = d) (!table))
  (* the free variables of p are in xs, and its defined names are in the table with as many parameters *)
  fun allowed xs p =
    let fun known x = List.exists (fn y => y = x) xs in
      case p of
        False => true
      | In (a, b) => known a andalso known b
      | Implies (q, r) => allowed xs q andalso allowed xs r
      | Forall (y, q) => allowed (y :: xs) q
      | Defined (d, ys) => List.all known ys andalso arity d = SOME (List.length ys)
    end
  fun distinct [] = true
    | distinct (x :: xs) = not (List.exists (fn y => y = x) xs) andalso distinct xs
  fun define (d, xs, p) =
    if Option.isSome (arity d) then raise Fail ("define: " ^ d ^ " is defined already")
    else if not (distinct xs) then raise Fail "define: a repeated parameter"
    else if not (allowed xs p) then raise Fail "define: another free variable or an unknown name"
    else (table := (d, xs, p) :: !table;
          Theorem (List.foldr Forall (Iff (Defined (d, xs), p)) xs))
end;
