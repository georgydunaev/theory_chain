(* theory_chain/Stage00/workshop/class_terms/examples.ML: small cases that test the coded definitions of the language with
   class terms. Load after theorem.ML. i, j, k are codes of three different variables. *)
structure Examples =
struct
  local
    open BaseLanguage BasePairs BaseInference Inductive Logic Rules
    structure D = BaseTrees
    val (i, j, k) = (v "i", v "j", v "k")
    val hs = [mem i u, mem j u, mem k u, differ i j, differ i k, differ j k, differ j i, differ k i, differ k j]
    val facts = grow (List.map D.assume hs)
    val (F, T) = (Falsum, Nil)
    fun impossible name p refute = (name, neg p, discharge p refute)
    (* a class term {i | p} whose code is in u, by the sequent th: impossible *)
    fun no_variable prems (i, p) th =
      let
        val expressions = List.mapPartial (fn th => case D.concl th of
          Meta ("Nx", i :: ts) => SOME (mps (at (i :: ts) Proof.absent_is_expression) [th]) | _ => NONE) prems
        val facts = expressions @ prems @ facts
      in D.impE (mps (at [i, code p] (D.assume no_class_is_a_variable)) [find_fact facts (mem i u), is_expression facts F p]) th end
    (* falsity in a case for x: a variable is a class term, or two different variables are equal. left: equations *)
    fun clash x prems left =
      let
        fun class_term (Abstract c, _, e) = SOME (c, sym e) | class_term (_, Abstract c, e) = SOME (c, e) | class_term _ = NONE
      in case (x, List.mapPartial class_term left) of
          (_, (c, e) :: _) => no_variable prems c (rewrite "m!" (mem (v "m!") u) e (find_fact facts (mem (#1 (sides e)) u)))
        | (Abstract c, []) =>
            if has prems (mem (code x) u) then no_variable prems c (find_fact prems (mem (code x) u)) else different prems left
        | _ => different prems left end
    and different prems left = ground (prems @ List.map #3 left @ List.map D.assume hs @ List.map D.refl [i, j, k]) Bot
    (* i is not free in x: impossible. path: x and the parts of it that lead to a free i *)
    fun is_free _ [] _ = raise Empty
      | is_free i ((kind, x) :: path) h =
          cases Nx [i] [kind, x] facts h Bot (fn _ => fn prems => fn left =>
            case path of
              (kind2, y) :: _ => if has prems (absent i kind2 y) then is_free i path (find_fact prems (absent i kind2 y)) else clash x prems left
            | [] => clash x prems left)
    val (ii, ij, ik, jk) = (Member (i, i), Member (i, j), Member (i, k), Member (j, k))
    val russell = Abstract (i, Not ii)
    val s = Abstract (j, Member (j, j))
    fun put_by name s vals ths = by (is_expression facts T s :: facts) Sx name [code s, i] vals ths
    val capture = Abstract (k, jk)                            (* j is free in this term *)
    val x' = P "x'"
    val all = [
      ("{i | not (i in i)} is a term", is_a T russell, is_expression facts T russell),
      impossible "a class term is no formula" (is_a F (Abstract (i, ii)))
        (fn h => cases Ex [] [F, Abstract (i, ii)] facts h Bot (fn _ => clash (Abstract (i, ii)))),
      impossible "i is free in {j | (i in j)}" (absent i T (Abstract (j, ij))) (is_free i [(T, Abstract (j, ij)), (F, ij), (T, Var i)]),
      ("i is not free in {i | (i in i)}", absent i T (Abstract (i, ii)), by facts Nx "bound_class" [i] [ii] [is_expression facts F ii]),
      ("a class term for i: (i in k) becomes ({j | (j in j)} in k)", put (code s) i F ik (Within (s, Var k)),
        put_by "member" s [Var i, Var k, s, Var k]
          [put_by "here" s [] [], put_by "absent" s [T, Var k] [by facts Nx "variable" [i] [Var k] []]]),
      impossible "a variable of the term would be captured: {k | (j in k)} for i in (all j (i in j))" (put (code capture) i F (Forall (j, ij)) x')
        (fn h => cases Sx [code capture, i] [F, Forall (j, ij), x'] facts h Bot (fn name => fn prems => fn left =>
          if name = "absent" then is_free i [(F, Forall (j, ij)), (F, ij), (T, Var i)] (find_fact prems (absent i F (Forall (j, ij))))
          else if name = "forall" then is_free j [(T, capture), (F, jk), (T, Var j)] (find_fact prems (absent j T capture))
          else clash (Forall (j, ij)) prems left))]
  in
    val _ = Definitions.examples ["i", "j", "k", "x'"] hs all
  end
end;
