(* theory_chain/Stage04/without_names.ML: proofs with defined names as proofs without them, in Stage03 and in Stage04.
   Load after to_stage03.ML. Untrusted: the results are theorems of the kernels S and K.

   The theorems inside Stage00 are about formulas without defined names. So this step comes first, and then ClassTerms can
   remove the class terms. The proof is in THEOREM.md, "Defined names". The variables that begin with "@" are kept for the
   templates: a formula with one is refused. *)
structure Templates =
struct
  open Language
  fun user x = if String.isPrefix "@" x then raise Fail (x ^ " is a variable of the templates") else x

  (* the value of a variable: the argument for a parameter, and itself for a bound variable *)
  fun value pairs itself x = case List.find (fn (y, _) => y = x) pairs of SOME (_, a) => a | NONE => itself x

  (* the template of d: its definition without names. Its n-th bound variable is @d.n, so different names have different
     bound variables, and no parameter is captured *)
  val table : (string * (variable list * formula)) list ref = ref []
  fun template (d, arity) =
    let
      val (xs, p) =
        case List.find (fn (e, _) => e = d) (!table) of
          SOME (_, found) => found
        | NONE =>
          (case List.find (fn (e, _, _) => e = d) (Kernel.definitions ()) of
             NONE => raise Fail ("template: " ^ d ^ " is not defined")
           | SOME (_, xs, p) =>
               let
                 val counter = ref 0
                 fun renamed p =
                   case p of
                     Implies (q, r) => let val q = renamed q in Implies (q, renamed r) end
                   | Forall (x, q) =>
                       let val q = renamed q
                           val y = (counter := !counter + 1; "@" ^ d ^ "." ^ Int.toString (!counter))
                       in Forall (y, substitute (y, x, q)) end
                   | _ => p
                 val found = (xs, renamed (translation p))
               in table := (d, found) :: !table; found end)
    in if List.length xs = arity then (xs, p) else raise Fail ("template: " ^ d ^ " with a wrong number of parameters") end

  and instance pairs p =
    let fun at x = value pairs (fn x => x) x in
      case p of
        False => False
      | In (a, b) => In (at a, at b)
      | Implies (p, q) => Implies (instance pairs p, instance pairs q)
      | Forall (x, p) => Forall (x, instance pairs p)
      | Defined _ => raise Fail "instance: a name in a template"
    end
  and translation p =
    case p of
      False => False
    | In (a, b) => In (user a, user b)
    | Implies (p, q) => Implies (translation p, translation q)
    | Forall (x, p) => Forall (user x, translation p)
    | Defined (d, xs) =>
        let val (ys, p) = template (d, List.length xs) in instance (ListPair.zip (ys, List.map user xs)) p end
end;

(* The rules of Stage03. A theorem is a list of assumptions, a formula, and a theorem of S: their translation.
   stage00 takes the theorems without names, the definitions, and the axioms of logic and comprehension with names. For any
   other theorem of Stage00 with names, see ../Stage02/without_definitions.ML. *)
functor Stage03WithoutNames (S : STAGE03) :
sig
  include STAGE03
  val result : theorem -> S.theorem
end =
struct
  open Templates
  type theorem = {assumptions : formula list, statement : formula, result : S.theorem}
  fun assumptions (a : theorem) = #assumptions a
  fun statement (a : theorem) = #statement a
  fun result (a : theorem) = #result a
  structure R = Derived (S)
  fun theorem g p th : theorem =
    let val allowed = List.map translation g in
      if S.statement th = translation p andalso List.all (fn q => List.exists (fn r => r = q) allowed) (S.assumptions th)
      then {assumptions = g, statement = p, result = th}
      else raise Fail "Stage03WithoutNames: the result is not the translation"
    end
  fun join g h = g @ List.filter (fn q => not (List.exists (fn p => p = q) g)) h

  fun assume p = theorem [p] p (S.assume (translation p))
  fun discharge p a = theorem (List.filter (fn q => q <> p) (assumptions a)) (Implies (p, statement a)) (S.discharge (translation p) (result a))
  fun modus_ponens a f =
    case statement f of
      Implies (p, q) =>
        if p = statement a then theorem (join (assumptions a) (assumptions f)) q (S.modus_ponens (result a) (result f))
        else raise Fail "modus_ponens: another premise"
    | _ => raise Fail "modus_ponens: not an implication"
  fun generalisation x a =
    if List.exists (free x) (assumptions a) then raise Fail ("generalisation: " ^ x ^ " is free in an assumption")
    else theorem (assumptions a) (Forall (x, statement a)) (S.generalisation x (result a))
  fun replace there back (p, q) =
    theorem (join (assumptions there) (assumptions back)) (Implies (p, q)) (S.replace (result there) (result back) (translation p, translation q))
  fun equal (k, x, y) (p, q) =
    theorem [] (Implies (Forall (k, Iff (In (k, x), In (k, y))), Implies (p, q))) (S.equal (k, x, y) (translation p, translation q))

  (* (p -> q) and (q -> p), where q is p with other names for bound variables *)
  fun itself p = let val th = S.discharge p (S.assume p) in (th, th) end
  fun chain (a, a') (b, b') =
    let fun follow one two = case S.statement one of
            Implies (p, _) => S.discharge p (S.modus_ponens (S.modus_ponens (S.assume p) one) two) | _ => raise Fail "chain"
    in (follow a b, follow b' a') end
  fun inside (there, back) (p, q) = (S.replace there back (p, q), S.replace back there (q, p))
  fun other_names (p, q) =
    if p = q then itself p else
    case (p, q) of
      (Implies (a, b), Implies (a', b')) =>
        chain (inside (other_names (a, a')) (p, Implies (a', b))) (inside (other_names (b, b')) (Implies (a', b), q))
    | (Forall (x, a), Forall (y, b)) =>
        let val a' = substitute (y, x, a)
        in chain (R.renaming y (x, a)) (inside (other_names (a', b)) (Forall (y, a'), q)) end
    | _ => raise Fail "other_names: another formula"

  fun definition (d, xs, p) =
    let
      val named = Defined (d, xs)
      val (there, back) = other_names (translation p, translation named)
    in theorem [] (List.foldr Forall (Iff (named, p)) xs) (List.foldr (fn (x, th) => S.generalisation x th) (R.iff_intro back there) xs) end
  (* the axioms that may have this statement; q: a formula of the axiom, which may have names *)
  fun axioms p =
    let fun both axiom (a, b) = if Kernel.statement (axiom a) = p handle Fail _ => false then [fn () => axiom b] else [] in
      (case p of Implies (Implies (Implies (q, False), False), _) => both Kernel.double_negation (q, translation q) | _ => []) @
      (case p of Implies (q, Implies (r, _)) => both Kernel.weakening ((q, r), (translation q, translation r)) | _ => []) @
      (case p of Implies (Implies (q, Implies (r, s)), _) =>
         both Kernel.frege ((q, r, s), (translation q, translation r, translation s)) | _ => []) @
      (case p of Implies (Forall (x, Implies (q, r)), _) =>
         both Kernel.quantified_implication ((x, q, r), (x, translation q, translation r)) | _ => []) @
      (case p of Implies (Forall (x, q), r) =>
         List.concat (List.map (fn t => both Kernel.instantiation ((t, x, q), (t, x, translation q))) (x :: variables r)) | _ => []) @
      (case p of Implies (Forall (a, Implies (Forall (x, Implies (Implies (Implies (_, Implies (Implies (_, Implies (q, False)), False)), _), False)), False)), False) =>
         both Kernel.comprehension ((a, x, q), (a, x, translation q)) | _ => [])
    end
  and variables p =
    case p of
      False => [] | In (a, b) => [a, b] | Implies (p, q) => variables p @ variables q | Forall (x, p) => x :: variables p
    | Defined (_, xs) => xs
  fun stage00 th =
    let val p = Kernel.statement th in
      if translation p = p then theorem [] p (S.stage00 th) else
      case List.find (fn (d, xs, q) => p = List.foldr Forall (Iff (Defined (d, xs), q)) xs) (Kernel.definitions ()) of
        SOME d => definition d
      | NONE =>
        (case axioms p of
           axiom :: _ => theorem [] p (S.stage00 (axiom ()))
         | [] => raise Fail "stage00: a theorem with names that is neither a definition nor an axiom")
    end
end;

(* The rules of Stage04, in the same way. Before: the theorems of the stage before, with names; K: the kernel for the
   results. *)
functor Stage04WithoutNames (structure S : STAGE03
                             structure Before : sig include STAGE03 val result : theorem -> S.theorem end
                             structure K : STAGE04 where type stage03 = S.theorem) :
sig
  include STAGE04 where type stage03 = Before.theorem
  val translation : Terms.formula -> Terms.formula
  val result : theorem -> K.theorem
end =
struct
  open Terms
  val user = Templates.user
  type stage03 = Before.theorem

  fun instance pairs p =
    let fun at x = Templates.value pairs Variable x in
      case p of
        L.False => False
      | L.In (a, b) => In (at a, at b)
      | L.Implies (p, q) => Implies (instance pairs p, instance pairs q)
      | L.Forall (x, p) => Forall (x, instance pairs p)
      | L.Defined _ => raise Fail "instance: a name in a template"
    end
  fun translation p =
    case p of
      False => False
    | In (s, t) => In (term s, term t)
    | Implies (p, q) => Implies (translation p, translation q)
    | Forall (x, p) => Forall (user x, translation p)
    | Defined (d, ts) =>
        let val (xs, p) = Templates.template (d, List.length ts) in instance (ListPair.zip (xs, List.map term ts)) p end
  and term (Variable x) = Variable (user x)
    | term (Class (x, p)) = Class (user x, translation p)

  type theorem = {assumptions : formula list, statement : formula, result : K.theorem}
  fun assumptions (a : theorem) = #assumptions a
  fun statement (a : theorem) = #statement a
  fun result (a : theorem) = #result a
  fun theorem g p th : theorem =
    let val allowed = List.map translation g in
      if K.statement th = translation p andalso List.all (fn q => List.exists (fn r => r = q) allowed) (K.assumptions th)
      then {assumptions = g, statement = p, result = th}
      else raise Fail "Stage04WithoutNames: the result is not the translation"
    end
  fun join g h = g @ List.filter (fn q => not (List.exists (fn p => p = q) g)) h

  fun stage03 th =
    if List.null (Before.assumptions th) then theorem [] (plain (Before.statement th)) (K.stage03 (Before.result th))
    else raise Fail "stage03: the theorem has assumptions"
  fun assume p = theorem [p] p (K.assume (translation p))
  fun discharge p a = theorem (List.filter (fn q => q <> p) (assumptions a)) (Implies (p, statement a)) (K.discharge (translation p) (result a))
  fun modus_ponens a f =
    case statement f of
      Implies (p, q) =>
        if p = statement a then theorem (join (assumptions a) (assumptions f)) q (K.modus_ponens (result a) (result f))
        else raise Fail "modus_ponens: another premise"
    | _ => raise Fail "modus_ponens: not an implication"
  fun generalisation x a =
    if List.exists (free x) (assumptions a) then raise Fail ("generalisation: " ^ x ^ " is free in an assumption")
    else theorem (assumptions a) (Forall (x, statement a)) (K.generalisation x (result a))
  fun double_negation p = theorem [] (Implies (Not (Not p), p)) (K.double_negation (translation p))
  fun instantiation (t, x, p) =
    if free_for (t, x, p) then theorem [] (Implies (Forall (x, p), substitute (t, x, p))) (K.instantiation (term t, x, translation p))
    else raise Fail "instantiation: the term is not free for the variable"
  fun class_term (k, x, p) =
    theorem [] (Iff (In (Variable x, Class (x, p)), And (Exists (k, In (Variable x, Variable k)), p))) (K.class_term (k, x, translation p))
end;
