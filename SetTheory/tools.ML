(* theory_chain/SetTheory/tools.ML: small steps that the proofs of this folder share. Load after ../Stage04/named_terms.ML and
   ../Stage04/tautology.ML. Untrusted: each step is made by S.

   To put a term into a proved formula is only easy if no bound variable gets in the way. So the proofs are written for
   variables that are letters, because the programs choose the names v0, v1, ... for bound variables. *)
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
  fun put_in (t, x, p) = substitute (t, x, if free_for (t, x, p) then p else Q.with_new_names (x :: variables_of_term t) p)
end;
