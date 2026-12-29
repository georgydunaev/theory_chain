(* theory_chain/Stage00/workshop/equality/examples.ML: small cases that test the coded definition of the exchange of equal
   classes. Load after theorem.ML and ../deduction/small.ML: a is (i in j), b is (j in k), c is (k in k). *)
structure Examples =
struct
  local
    open BaseLanguage BasePairs BaseInference Inductive Logic Small
    structure D = BaseTrees
    val f = fm
    val (hi, hj, hk) = (known (mem i w), known (mem j w), known (mem k w))
    fun le name parts ths = mps (use_rule Le name [i, j] parts) (hi :: hj :: ths)
    val in_k = Member (i, k)                                  (* b is (i in k) with j for i *)
    val in_k_to_b = le "left" [k] [hk]
    val all = [
      theorem "one occurrence is replaced, another is kept: ((i in k) -> (i in k)) becomes ((j in k) -> (i in k))"
        (exchanged (i, j) (To (in_k, in_k)) (To (b, in_k)))
        (le "to" (List.map code [in_k, in_k, b, in_k]) [f in_k, f in_k, f b, f in_k, in_k_to_b, le "same" [code in_k] [f in_k]]),
      theorem "both variables of an atom: (i in i) becomes (j in j)" (exchanged (i, j) (Member (i, i)) (Member (j, j)))
        (le "both" [] []),
      theorem "replacement under another quantifier: (all k (i in k)) becomes (all k (j in k))"
        (exchanged (i, j) (Forall (k, in_k)) (Forall (k, b)))
        (le "forall" [k, code in_k, code b] [hk, known (differ k i), known (differ k j), f in_k, f b, in_k_to_b]),
      impossible "replacement inside (all j ...) is impossible: (all j (i in k)) does not become (all j (j in k))"
        (exchanged (i, j) (Forall (j, in_k)) (Forall (j, b)))
        (fn h => cases Le [i, j] [Forall (j, in_k), Forall (j, b)] facts h Bot (fn name => fn prems => fn left =>
          if name = "forall" then ground (prems @ facts @ [D.refl j]) Bot
          else case left of          (* nothing is replaced: j would be i *)
              (s, r, e) :: _ => (case solve facts [] (s, r, e) ([], []) of
                Solved (_, es) => ground (facts @ List.map #3 es) Bot | Clash bot => bot)
            | [] => raise BASE "example"))]
  in
    val _ = Definitions.examples ["i", "j", "k"] hs all
  end
end;
