(* theory_chain/Stage00/workshop/deduction/small.ML: names and small steps for the examples. Load before an
   examples.ML of this logic. i, j, k are codes of three different variables. *)
structure Small =
struct
  local
    open BaseLanguage BasePairs BaseInference Inductive Logic
    structure D = BaseTrees
  in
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
    (* i is not free in any formula of the empty list *)
    val i_free_in_none = D.allI "x'" (discharge (occurs_in x' Nil) (fn h => nothing_in_nil x' h (not_free i x')))
    (* i is not free in all formulas of the list of a = (i in j): impossible *)
    fun i_free_in_a h = i_in j (mps (at [code a] h) [oc_here a Nil])
  end
end;
