(* theory_chain/SetTheory/stage00_rules.ML: names for the rules of Stage00 for the checker, which are in stage_checkers.ML, and what a sequent
   of Stage01 says in Stage00. Load after stage_checkers.ML. Definitions only. *)
structure Stage00Rules =
struct
  local
    open Terms Names CodeNames QuantifierNames ProgramNames CheckerNames StageRules
  in
    val theorem = StageRules.theorem
    val shared = 22                                        (* the rules before this number are those of Stage01 *)
    val first_axiom = 30                                   (* the four axioms of set theory: the rules 41 to 44 of Stage01 *)
    fun is_theorem p = C (theorem, p)
    val stage00_rules = StageRules.stage00_rules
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
