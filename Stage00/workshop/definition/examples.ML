(* theory_chain/Stage00/workshop/definition/examples.ML: small cases that test the coded definitions. Load after
   theorem.ML and ../deduction/small.ML: a is (i in j). *)
structure Examples =
struct
  local
    open BaseLanguage BasePairs BaseInference Inductive Logic Small
    structure D = BaseTrees
    val d_formula = D.assume d_is_formula
    val d_new = D.conjE1 Proof.d_unchanged
    val new_a = form Fn facts a
    fun tr x y = Meta ("Tr", [code x, code y])
    fun pn x = Meta ("Pr'", [code x])
    val name_to_d = mps (use_rule Tr "defined" [] []) [d_formula]
    val (na, da) = (To (Defined, a), To (d, a))
    val fs = d_new :: facts
    val whole = Forall (i, na)
    val all = [
      theorem "the name in a formula becomes d: (all i (name -> a)) becomes (all i (d -> a))" (tr whole (Forall (i, da)))
        (mps (use_rule Tr "forall" [] [i, code na, code da]) [known (mem i w), form Fn fs na, form Fm (d_formula :: facts) da,
          mps (use_rule Tr "to" [] (List.map code [Defined, a, d, a])) [form Fn fs Defined, new_a, d_formula, fm a, name_to_d,
            mps (use_rule Tr "member" [] [i, j]) [known (mem i w), known (mem j w)]]]),
      impossible "the defined name is no formula of the old system" (Meta ("Fm", [code Defined]))
        (fn h => cases Fm [] [Defined] facts h Bot possible),
      impossible "the name does not stay: (name -> a) does not become (name -> a)" (tr na na)
        (fn h => cases Tr [] [na, na] facts h Bot (fn _ => fn prems => fn _ =>
          cases Fm [] [Defined] facts (find_fact prems (Meta ("Fm", [code Defined]))) Bot possible)),
      theorem "a theorem with the defined name: (name -> d)" (pn (To (Defined, d))) (mps (use_rule Pn "unfold" [] []) [d_new])]
  in
    val _ = Definitions.examples ["i", "j", "k"] hs all
  end
end;
