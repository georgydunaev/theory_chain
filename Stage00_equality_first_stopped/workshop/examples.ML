(* theory_chain/Stage00/workshop/examples.ML: small cases that test the coded definitions.
   Load after first_theorem.ML. i, j, k are codes of three different variables. *)
structure Examples =
struct
  local
    open BaseLanguage BasePairs BaseInference Inductive Logic Translation
    structure D = BaseTrees
    val (i, j, k) = (v "i", v "j", v "k")
    val hs = [mem i w, mem j w, mem k w, differ i j, differ i k, differ j k, differ j i, differ k i, differ k j]
    val facts = List.map D.assume hs
    fun known a = find_fact facts (mem a w)
    fun apart a b = find_fact facts (differ a b)
    fun clash th a b = D.impE (apart a b) th        (* th: a = b *)
    fun sf a b = Meta ("Sf", [j, i, code a, code b])
    fun nf p = Meta ("Nf", [i, code p])
    val at_w = fn u => fform facts u
    fun atom (a, a2, b, b2) (va, vb) =
      mps (use_rule Sf "member" [j, i] [a, b, a2, b2]) [known j, known i, known a, known b, known a2, known b2, va, vb]
    val replaced = ground [] (becomes (j, i) i j)
    fun unchanged a = ground [apart a i] (becomes (j, i) a a)
    (* i is not not-free in (i in c) *)
    fun free_in c h =
      cases Nf [i] [Member (i, c)] facts h Bot (fn _ => fn prems => fn _ =>
        D.impE (find_fact prems (differ i i)) (D.refl i))
    (* i is free in (all c (i in c)), for c different from i *)
    fun free_under c h =
      cases Nf [i] [Forall (c, Member (i, c))] facts h Bot (fn name => fn prems => fn left =>
        if name = "bound" then (case left of (_, _, e) :: _ => clash e c i | [] => raise BASE "free_under")
        else free_in c (find_fact prems (nf (Member (i, c)))))
    fun theorem name th =
      (Definitions.conclude FirstTheorem.conditions (lemma (generalise ["i", "j", "k"] hs th));
       print ("\n@@example " ^ name ^ "\n"))
  in
    (* (all k (i in k))[j/i] is (all k (j in k)) *)
    val _ = theorem "substitution under another quantifier"
      (let val (p, p2) = (Member (i, k), Member (j, k))
       in mps (use_rule Sf "forall" [j, i] [k, code p, code p2])
            [known j, known i, known k, apart k i, apart k j, at_w p, at_w p2, atom (i, j, k, k) (replaced, unchanged k)] end)
    (* j is not free for i in (all j (i in j)): no y is the result of the substitution *)
    val _ = theorem "FFI refuses a capture"
      (let val h = Meta ("Sf", [j, i, code (Forall (j, Member (i, j))), v "y"])
       in D.allI "y" (D.impI h (cases Sf [j, i] [Forall (j, Member (i, j)), Var (v "y")] facts (D.assume h) Bot
            (fn name => fn prems => fn _ =>
              if name = "none" then free_under j (find_fact prems (nf (Forall (j, Member (i, j)))))
              else D.impE (find_fact prems (differ j j)) (D.refl j)))) end)
    (* (all i (i in i))[j/i] is (all i (i in i)): i is not free in it *)
    val _ = theorem "a bound variable is not replaced"
      (let val p = Member (i, i)
       in mps (use_rule Sf "none" [j, i] [i, code p])
            [known j, known i, known i, at_w p, mps (use_rule Nf "bound" [i] [code p]) [known i, at_w p]] end)
    (* (i in k)[j/i] is not (i in k) *)
    val _ = theorem "a free variable must be replaced"
      (let val h = sf (Member (i, k)) (Member (i, k))
       in D.impI h (cases Sf [j, i] [Member (i, k), Member (i, k)] facts (D.assume h) Bot (fn _ => fn prems => fn _ =>
            ground [apart i j, find_fact prems (becomes (j, i) i i)] Bot)) end)
    (* the translation of (i = j) is (all z ((z in i) <-> (z in j))), and not (i = j) *)
    val _ = theorem "translation of an equation"
      (translate facts (Same (i, j)) (same_elements (z, i, j)))
    val _ = theorem "an equation is not left as it is"
      (let val h = tr (code (Same (i, j))) (code (Same (i, j)))
       in D.impI h (cases Tr [] [Same (i, j), Same (i, j)] (D.assume z_in_w2 :: facts) (D.assume h) Bot (fn _ => fn _ => fn _ => raise BASE "possible")) end)
  end
end;
