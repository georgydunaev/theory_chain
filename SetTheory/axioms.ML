(* theory_chain/SetTheory/axioms.ML: codes of the axioms of set theory, in Stage04. Load after expressions.ML. Definitions only.

   They are those of ../Stage00/kernel.ML. There the bound variables have fixed names. Here they may be any variables that are
   different where this is necessary. *)
structure AxiomNames =
struct
  local
    open Terms Names Symbols CodeNames QuantifierNames SequentNames LeibnizNames ExpressionNames
    val v = Variable
    val [a, b, c, e, i, k, p] = List.map v ["a", "b", "c", "e", "i", "k", "p"]
    fun ins c ts = List.map (fn t => In (t, c)) ts
    fun all_of [p] = p | all_of (p :: ps) = And (p, all_of ps) | all_of [] = Not False
    fun different pairs = List.map (fn (s, t) => Not (Equal (s, t))) pairs
    fun clause xs side result : Clauses.clause = {variables = xs, side = all_of side, premises = [], result = result}
  in
    (* the code of (p or q) *)
    fun Either (p, q) = To (Negation p, q)
    fun set_axiom_clauses (w, f, nf) =
      [(* extensionality: (all a (all b ((a = b) -> (all c ((a in c) -> (b in c)))))) *)
       clause ["a", "b", "c", "k"] (ins w [a, b, c, k] @ different [(a, b), (a, c), (b, c), (k, a), (k, b)])
         (All (a, All (b, To (Same k (a, b), All (c, To (Member (a, c), Member (b, c))))))),
       (* comprehension: (exists a (all i ((i in a) iff (i is a set and p)))) *)
       clause ["a", "i", "k", "p"] (ins w [a, i, k] @ ins f [p] @ [In (Ordered (a, p), nf)] @ different [(a, i), (k, i)])
         (Some (a, All (i, Both (Member (i, a), Conj (IsSet k i, p))))),
       (* pairing: (all a (all b (a is a set -> (b is a set -> (exists c (c is a set and (all i ((i in c) iff ((i = a) or (i = b)))))))))) *)
       clause ["a", "b", "c", "i", "k"]
         (ins w [a, b, c, i, k] @ different [(a, b), (a, c), (b, c), (i, a), (i, b), (i, c), (k, a), (k, b), (k, c), (k, i)])
         (All (a, All (b, To (IsSet k a, To (IsSet k b,
           Some (c, Conj (IsSet k c, All (i, Both (Member (i, c), Either (Same k (i, a), Same k (i, b))))))))))),
       (* the empty set: (exists e (e is a set and (all i (not (i in e))))) *)
       clause ["e", "i", "k"] (ins w [e, i, k] @ different [(e, i), (k, e)])
         (Some (e, Conj (IsSet k e, All (i, Negation (Member (i, e))))))]
    local val axioms = symbol "setaxioms" ["w", "f", "nf"] (Clauses.Least (set_axiom_clauses (v "w", v "f", v "nf")))
    in fun SetAxiomsFor (w, f, nf) = axioms [w, f, nf] end
    (* for the formulas with variables from w *)
    fun SetAxioms w = SetAxiomsFor (w, QFormulas w, NotFree w)
  end
end;
