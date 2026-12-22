(* theory_chain/Stage00/workshop/deduction/examples.ML: small cases that test the coded definitions. Load after
   theorem.ML. i, j, k are codes of three different variables. *)
structure Examples =
struct
  local
    open BaseLanguage BasePairs BaseInference Inductive Logic
    structure D = BaseTrees
    val (i, j, k) = (v "i", v "j", v "k")
    val hs = [mem i w, mem j w, mem k w, differ i j, differ i k, differ j k, differ j i, differ k i, differ k j]
    val facts = List.map D.assume hs
    val known = find_fact facts
    val fm = form Fm facts
    fun sq l x = Meta ("Sq", [code l, code x])
    fun im l x y = Meta ("Im", [code l, code x, code y])
    fun theorem name goal th = (name, goal, th)
    fun impossible name p refute = theorem name (neg p) (discharge p refute)
    val possible = fn _ => fn _ => fn _ => raise BASE "possible"
    val (a, b, c) = (Member (i, j), Member (j, k), Member (k, k))      (* i is free in a, not in b *)
    val ls = form Ls (List.map fm [a, b, c] @ facts)
    fun list us = List.foldr Cons Nil us
    fun oc_here u l = mps (use_rule Oc "here" [] [code u, code l]) [fm u, ls l]
    (* i is not free in (i in c): impossible *)
    fun i_in c h = cases Nf [i] [Member (i, c)] facts h Bot (fn _ => fn prems => fn _ =>
      D.impE (find_fact prems (differ i i)) (D.refl i))
    val b_without_i = mps (use_rule Nf "member" [i] [j, k]) (List.map known [mem i w, mem j w, mem k w, differ j i, differ k i])
    (* no formula occurs in the empty list *)
    fun nothing_in_nil u h goal = cases Oc [] [u, Nil] facts h goal possible
    val x' = P "x'"
    fun i_free_in_none [] = D.allI "x'" (discharge (occurs_in x' Nil) (fn h => nothing_in_nil x' h (not_free i x')))
      | i_free_in_none _ = raise Empty
    (* (a -> a) in Stage01, without assumptions *)
    val aa = To (a, a)
    val one = list [a]
    val a_from_a = mps (use_rule Sq "assumption" [] [code one, code a]) [ls one, fm a, oc_here a Nil]
    val identity = mps (use_rule Sq "discharge" [] [code Nil, code a, code a]) [ls Nil, fm a, fm a, a_from_a]
    val all_aa = Forall (i, aa)
    val generalised = mps (use_rule Sq "gen" [] [code Nil, i, code aa]) [ls Nil, known (mem i w), fm aa, i_free_in_none [], identity]
    fun ff x = Meta ("Ff", [j, i, code x])
    fun su x y = Meta ("Su", [j, i, code x, code y])
    val ff_a = mps (use_rule Ff "member" [j, i] [i, j]) (List.map known [mem j w, mem i w, mem i w, mem j w])
    val su_a = mps (use_rule Su "member" [j, i] [i, j, j, j]) (List.map known [mem j w, mem i w, mem i w, mem j w, mem j w, mem j w] @
      [ground [D.refl i, D.refl j] (becomes (j, i) i j), ground [known (differ j i), D.refl j] (becomes (j, i) j j)])
    val nil_in_one = D.allI "x'" (discharge (occurs_in x' Nil) (fn h => nothing_in_nil x' h (occurs_in x' one)))

    val all = [
      theorem "(a -> a) is provable without assumptions" (sq Nil aa) identity,
      theorem "a generalised theorem may be used beside an assumption with the variable" (sq one all_aa)
        (mps (use_rule Sq "more" [] [code Nil, code one, code all_aa]) [ls Nil, ls one, fm all_aa, nil_in_one, generalised]),
      impossible "generalisation over i is impossible with the assumption (i in j)" (free_in_none i one)
        (fn h => i_in j (mps (at [code a] h) [oc_here a Nil])),
      theorem "generalisation over i is possible with the assumption (j in k)" (free_in_none i (list [b]))
        (D.allI "x'" (discharge (occurs_in x' (list [b])) (fn h => cases Oc [] [x', list [b]] facts h (not_free i x')
          (fn name => fn prems => fn left =>
            if name = "later" then nothing_in_nil x' (find_fact prems (occurs_in x' Nil)) (not_free i x')
            else case left of
              (_, _, e) :: _ => rewrite "m!" (Meta ("Nf", [i, v "m!"])) e b_without_i | [] => raise BASE "example")))),
      theorem "the list a, b before c means (b -> (a -> c))" (im (list [a, b]) c (To (b, To (a, c))))
        (let val whole = To (b, To (a, c))
             val last = mps (use_rule Im "nil" [] [code whole]) [fm whole]
             val second = mps (use_rule Im "cons" [] (List.map code [b, Nil, To (a, c), whole])) [fm b, ls Nil, fm (To (a, c)), fm whole, last]
         in mps (use_rule Im "cons" [] (List.map code [a, list [b], c, whole])) [fm a, ls (list [b]), fm c, fm whole, second] end),
      impossible "the list a before c does not mean c" (im one c c)
        (fn h => cases Im [] [one, c, c] facts h Bot (fn _ => fn prems => fn _ =>
          cases Im [] [Nil, To (a, c), c] facts (find_fact prems (im Nil (To (a, c)) c)) Bot
            (fn _ => fn _ => fn left => case left of        (* c = (a -> c) *)
               [(s, r, e)] => (case solve facts [] (s, r, e) ([], []) of Clash bot => bot | _ => raise BASE "possible")
             | _ => raise BASE "possible"))),
      (* j is not free for i in (all j (i in j)) *)
      impossible "FFI refuses a capture" (ff (Forall (j, a)))
        (fn h => cases Ff [j, i] [Forall (j, a)] facts h Bot (fn name => fn prems => fn _ =>
          if name = "forall" then D.impE (find_fact prems (differ j j)) (D.refl j)
          else cases Nf [i] [Forall (j, a)] facts (find_fact prems (not_free i (Forall (j, a)))) Bot (fn name => fn prems => fn left =>
            if name = "bound" then (case left of (_, _, e) :: _ => D.impE (known (differ j i)) e | [] => raise BASE "example")
            else i_in j (find_fact prems (not_free i a))))),
      theorem "FFI allows another quantifier: j is free for i in (all k (i in j))" (ff (Forall (k, a)))
        (mps (use_rule Ff "forall" [j, i] [k, code a]) [known (mem j w), known (mem i w), known (mem k w), known (differ k j), fm a, ff_a]),
      theorem "substitution replaces a free variable: (i in j)[j/i] is (j in j)" (su a (Member (j, j))) su_a,
      impossible "substitution replaces a free variable: (i in j)[j/i] is not (i in j)" (su a a)
        (fn h => cases Su [j, i] [a, a] facts h Bot (fn _ => fn prems => fn _ =>
          ground [find_fact prems (becomes (j, i) i i), known (differ i j), D.refl i] Bot)),
      theorem "substitution keeps a bound variable: (all i (i in j))[j/i] is (all i (i in j))" (su (Forall (i, a)) (Forall (i, a)))
        (mps (use_rule Su "bound" [j, i] [code a]) [known (mem j w), known (mem i w), fm a]),
      theorem "substitution does not exclude a capture: (all j (i in j))[j/i] is (all j (j in j))" (su (Forall (j, a)) (Forall (j, Member (j, j))))
        (mps (use_rule Su "forall" [j, i] [j, code a, code (Member (j, j))])
          [known (mem j w), known (mem i w), known (mem j w), known (differ j i), fm a, fm (Member (j, j)), su_a])]
  in
    val _ = Definitions.examples ["i", "j", "k"] hs all
  end
end;
