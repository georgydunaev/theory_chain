(* theory_chain/SetTheory/tools.ML: small steps that the proofs of this folder share. Load after ../Stage04/named_terms.ML and
   ../Stage04/tautology.ML. Untrusted: each step is made by S.

   To put a term into a proved formula is only easy if no bound variable gets in the way. So the proofs are written for
   variables that are letters, because the programs choose the names v0, v1, ... for bound variables. *)
structure Symbols =
struct
  open Terms
  (* the variables that are bound at a place where z is free *)
  fun above z =
    let
      fun formula names p =
        case p of
          False => []
        | In (s, t) => term names s @ term names t
        | Implies (p, q) => formula names p @ formula names q
        | Forall (x, p) => if x = z then [] else formula (x :: names) p
        | Defined (_, ts) => List.concat (List.map (term names) ts)
      and term names (Variable x) = if x = z then names else []
        | term names (Class (x, p)) = formula names (Forall (x, p))
    in List.foldl (fn (x, xs) => if List.exists (fn y => x = y) xs then xs else x :: xs) [] o term [] end
  (* t with new names for its bound variables, the n-th is name.n, and then the terms given for the variables xs of t. Such a
     name is never free in a term that is given: if it is, there is an error. So the same term results from any way to put terms
     into it. A name with a point stays, because it comes from another symbol: so equal terms are found at once *)
  fun symbol name xs t =
    let
      val count = ref 0
      fun bound (x, p) =
        let val z = if Char.contains x #"." then x else (count := !count + 1; name ^ "." ^ Int.toString (!count))
        in (z, substitute (Variable z, x, formula p)) end
      and formula p =
        case p of
          False => False
        | In (s, t) => let val s = term s in In (s, term t) end
        | Implies (p, q) => let val p = formula p in Implies (p, formula q) end
        | Forall xp => Forall (bound xp)
        | Defined (d, ts) => Defined (d, List.map term ts)
      and term t = case t of Variable _ => t | Class xp => Class (bound xp)
      val body = term t
      val places = List.map (fn x => (x, name ^ ".place." ^ x)) xs
      val body = List.foldl (fn ((x, z), t) => substitute_in_term (Variable z, x, t)) body places
      val places = List.map (fn (_, z) => (z, above z body)) places
      fun put ((z, names), t, body) =
        case List.find (fn x => free_in_term x t) names of
          SOME x => raise Fail (name ^ ": the variable " ^ x ^ " of a term is bound in this symbol")
        | NONE => substitute_in_term (t, z, body)
    in fn ts => ListPair.foldlEq put body (places, ts) end
end;

functor Tools (structure Before : STAGE03 structure S : STAGE04 where type stage03 = Before.theorem
               val definitions : Kernel.theorem list) =
struct
  structure Q = TermEquality (structure Before = Before structure S = S val definitions = definitions)
  structure N = NamedTerms (structure Before = Before structure S = S val definitions = definitions)
  structure Rules = TermRules (S)
  structure T = Tautologies (S)
  open Terms
  val by = T.by
  fun use a f = S.modus_ponens a f
  fun chain ps q = List.foldr Implies q ps                                     (* (p1 -> (p2 -> ... q)) *)
  fun every xs p = List.foldr Forall p xs
  fun some xs p = List.foldr Exists p xs
  fun close xs th = List.foldr (fn (x, th) => S.generalisation x th) th xs
  fun given ps th = List.foldr (fn (p, th) => S.discharge p th) th ps
  (* terms for the variables of a closed theorem; the names of bound variables as in p *)
  fun at ts th p = Q.replace [] (List.foldl (fn (t, th) => Q.put t th) th ts) p
  (* from (exists y p) and a proof of r from p, with x for y: r. x is new *)
  fun take x c proof =
    case S.statement c of
      Implies (Forall (y, Implies (p, False)), False) =>
        let val q = substitute (Variable x, y, p)
        in Rules.exists_elim (Q.replace [] c (Exists (x, q))) (proof (S.assume q)) end
    | _ => raise Fail "take"
  (* from p[t/x], perhaps with other names for bound variables: (exists x p) *)
  fun witness (t, x, p) th = Rules.exists_intro (t, x, p) (Q.replace [] th (substitute (t, x, p)))
  (* p[t/x], with new names for bound variables if this is necessary *)
  fun put_in (t, x, p) = substitute (t, x, if free_for (t, x, p) then p else Q.with_new_names t p)
  (* terms for the first variables of a closed theorem (all x1 (... -> (all x2 ...))), all at once. First these variables get the
     names arg.1, arg.2, ..., so a term with a variable of the theorem is no problem. The premises between the quantifiers, and
     then the one after the last, come first in the result *)
  fun values th ts =
    let
      fun arg i = "arg." ^ Int.toString i
      fun open_all _ [] th = (th, [])
        | open_all i (t :: ts) th =
            (case S.statement th of
               Implies (h, _) => let val (th, hs) = open_all i (t :: ts) (use (S.assume h) th) in (th, h :: hs) end
             | _ => open_all (i + 1) ts (Rules.all_elim (Variable (arg i)) th))
      val (th, hs) = open_all 1 ts th
      val th = close (List.tabulate (List.length ts, fn i => arg (i + 1))) (given hs th)
    in List.foldl (fn (t, th) => Rules.all_elim t th) th ts end
end;
