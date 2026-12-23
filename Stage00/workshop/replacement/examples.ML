(* theory_chain/Stage00/workshop/replacement/examples.ML: small cases that test the coded definition of replacement.
   Load after theorem.ML and ../deduction/small.ML: a is (i in j), b is (j in k), c is (k in k). *)
structure Examples =
struct
  local
    open BaseLanguage BasePairs BaseInference Inductive Logic Small
    structure D = BaseTrees
    val f = fm
    (* the clause of Re, for the list l and the formulas u, u2 *)
    fun re name (l, u, u2) parts ths = mps (use_rule Re name (List.map code [l, u, u2]) parts) (ls l :: f u :: f u2 :: ths)
    (* two different variables would be equal: impossible *)
    fun equal (s, r) e = case solve facts [] (s, r, e) ([], []) of
        Solved (_, es) => ground (facts @ List.map #3 es) Bot | Clash bot => bot
    val ab = (Nil, a, b)
    val a_to_b = re "here" ab [] []
    val every = (Forall (i, b), Forall (i, c))
    val all = [
      theorem "one occurrence is replaced, another is kept: (a -> a) becomes (b -> a)" (replaced ab (To (a, a)) (To (b, a)))
        (re "to" ab (List.map code [a, a, b, a]) [f a, f a, f b, f a, a_to_b, re "same" ab [code a] [f a]]),
      theorem "replacement under a quantifier without assumptions, with a capture: (all i a) becomes (all i b)"
        (replaced ab (Forall (i, a)) (Forall (i, b)))
        (re "forall" ab [i, code a, code b] [known (mem i w), f a, f b, i_free_in_none, a_to_b]),
      impossible "a formula other than a is not replaced: c does not become b" (replaced ab c b)
        (fn h => cases Re (List.map code [Nil, a, b]) [c, b] facts h Bot (fn name => fn _ => fn left =>
          case left of (s, r, e) :: _ => equal (s, if name = "here" then a else r) e | [] => raise BASE "example")),
      impossible "replacement under a quantifier is impossible if i is free in the assumption a: (all i b) does not become (all i c)"
        (replaced (list [a], b, c) (#1 every) (#2 every))
        (fn h => cases Re (List.map code [list [a], b, c]) [#1 every, #2 every] facts h Bot (fn name => fn prems => fn left =>
          if name = "forall" then i_free_in_a (find_fact prems (free_in_none i (list [a])))
          else case left of (s, r, e) :: _ => equal (s, if name = "here" then b else r) e | [] => raise BASE "example"))]
  in
    val _ = Definitions.examples ["i", "j", "k"] hs all
  end
end;
