(* theory_chain/SetTheory/stage00_rules.ML: the rules of Stage00 for the checker. Load after stage_checkers.ML. Definitions only.

   The first 22 rules, about formulas, free variables and substitution, are those of Stage01. In Stage00 a theorem has no assumptions, so
   there are no lists: the fact "p is a theorem" has the number 21, which no fact of the other stages has. *)
structure Stage00Rules =
struct
  local
    open Terms Names CodeNames QuantifierNames ProgramNames CheckerNames StageRules
    val [i, j, p, q, r] = List.map X ["i", "j", "p", "q", "r"]
    fun to (p, q) = C (2, D (p, q)) fun all (i, p) = C (4, D (i, p)) fun no p = to (p, C (0, K No_parts))
    fun is_formula p = C (formula, p)
    fun rule variables premises result : rule = {variables = variables, different = [], premises = premises, result = result}
  in
    val theorem = 21
    val shared = 22                                        (* the rules before this number are those of Stage01 *)
    val first_axiom = 30                                   (* the four axioms of set theory: the rules 41 to 44 of Stage01 *)
    fun is_theorem p = C (theorem, p)
    val stage00_rules : rule list = List.take (stage01_rules, shared) @
      [rule ["p", "q"] [is_formula p, is_formula q] (is_theorem (to (p, to (q, p)))),
       rule ["p", "q", "r"] [is_formula p, is_formula q, is_formula r] (is_theorem (to (to (p, to (q, r)), to (to (p, q), to (p, r))))),
       rule ["p"] [is_formula p] (is_theorem (to (no (no p), p))),
       rule ["i", "p", "q", "j"] [C (free_for, D (j, D (i, p))), C (becomes, D (j, D (i, D (p, q))))] (is_theorem (to (all (i, p), q))),
       rule ["i", "p", "q"] [C (not_free, D (i, p)), is_formula q] (is_theorem (to (all (i, to (p, q)), to (p, all (i, q))))),
       rule ["q", "p"] [is_theorem p, is_theorem (to (p, q)), is_formula q] (is_theorem q),
       rule ["i", "p"] [is_theorem p] (is_theorem (all (i, p))),
       rule ["p"] [C (axiom, p)] (is_theorem p)] @
      List.take (List.drop (stage01_rules, 41), 4)
    (* z is (l => p): the triples (l, p, z) in Chains. For the empty list it is p, and for the list l with one more formula d it is (l => (d -> p)).
       So for a sequent (l, p) of Stage01 this is what it says in Stage00 *)
    val chain_clauses : Clauses.clause list =
      let val [d, l, p, z] = List.map Variable ["d", "l", "x", "z"]
          fun sets [a] = Set a | sets (a :: rest) = And (Set a, sets rest) | sets [] = Not False
      in [{variables = ["x"], side = Set p, premises = [], result = Triple (Nil, p, p)},
          {variables = ["d", "l", "x", "z"], side = sets [d, l, p, z], premises = [Triple (l, To (d, p), z)], result = Triple (Cons (d, l), p, z)}] end
    val Chains = Clauses.Least chain_clauses
  end
end;
