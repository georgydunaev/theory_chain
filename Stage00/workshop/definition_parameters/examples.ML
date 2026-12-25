(* theory_chain/Stage00/workshop/definition_parameters/examples.ML: small cases that test the coded definitions. Load
   after theorem.ML. i, j, k are three variables of the new system, z is another one, d is a name. *)
structure Examples =
struct
  local
    open BaseLanguage BasePairs BaseInference Inductive Logic
    structure D = BaseTrees
    val (i, j, k, z, d) = (v "i", v "j", v "k", v "z", v "d")
    fun list xs = List.foldr (fn (x, l) => Cons (Var x, l)) Nil xs
    fun name xs = Named (d, list xs)
    fun allowed xs = mem (code (name xs)) (v "g0")
    fun new x = mem x w0
    val hs = [new i, new j, new k, mem z w, neg (new z), mem d (v "n0"), allowed [i, j], allowed [k, j],
              differ i j, differ j i, differ i k, differ k i, differ j k, differ k j]
    val given = List.map D.assume hs
    val h_variables = D.assume new_variables_are_variables
    val facts = List.map (fn x => mps (at [x] h_variables) [D.assume (new x)]) [i, j, k] @ given
    val known = find_fact facts
    fun va xs = form Va facts (list xs)
    val fm = form Fm facts
    val fn' = form Fn (List.map va [[i, j], [k, j]] @ facts)
    fun theorem name goal th = (name, goal, th)
    fun impossible name p refute = theorem name (neg p) (discharge p refute)
    fun value xs ys x y = Meta ("Vl", [code (list xs), code (list ys), x, y])
    fun is x y = Meta ("Is", List.map code [list [i, j], list [j, i], x, y])
    (* the template (all z ((z in i) -> (z in j))) with the parameters i, j, and its instance for j, i *)
    fun body x y = To (Member (z, x), Member (z, y))
    val own = mps (use_rule Vl "own" [] [code (list [i, j]), code (list [j, i]), z]) [va [i, j], va [j, i], known (mem z w), known (neg (new z))]
    val first = mps (use_rule Vl "here" [] [i, code (list [j]), j, code (list [i])]) [va [j], va [i], known (new i), known (new j)]
    val second = mps (use_rule Vl "later" [] [i, code (list [j]), j, code (list [i]), j, i])
      [va [j], va [i], known (new i), known (new j), known (new j), known (new i), known (differ i j),
       mps (use_rule Vl "here" [] [j, code Nil, i, code Nil]) [va [], va [], known (new j), known (new i)]]
    fun by name vars ths = mps (use_rule Is name (List.map code [list [i, j], list [j, i]]) vars) (va [i, j] :: va [j, i] :: ths)
    fun atom x y value_of = by "member" [z, x, z, y] (List.map (fn a => known (mem a w)) [z, x, z, y] @ [own, value_of])
    val exchanged =
      let val ps = [Member (z, i), Member (z, j), Member (z, j), Member (z, i)]
          val inside = by "to" (List.map code ps) (List.map fm ps @ [atom i j first, atom j i second])
      in by "forall" [z, code (body i j), code (body j i)] [known (mem z w), known (neg (new z)), fm (body i j), fm (body j i), inside] end
    val moved =
      let
        fun becomes_by a b = ground (D.refl a :: D.refl b :: given) (becomes (k, i) a b)
        val variables = [known (new k), known (new i)]
        val nil_moved = mps (use_rule Sb "nil" [k, i] []) variables
        fun cons (x, xs) (y, ys) th = mps (use_rule Sb "cons" [k, i] [x, code (list xs), y, code (list ys)])
          (variables @ [known (new x), known (new y), va xs, va ys, becomes_by x y, th])
        val lists = cons (i, [j]) (k, [j]) (cons (j, []) (j, []) nil_moved)
      in mps (use_rule Sn "named" [k, i] [d, code (list [i, j]), code (list [k, j])])
           (variables @ [known (mem d (v "n0")), va [i, j], fn' (name [i, j]), va [k, j], fn' (name [k, j]), lists]) end
    val all = [
      theorem "the variables are put for the parameters all at once: (all z ((z in i) -> (z in j))) for j, i is (all z ((z in j) -> (z in i)))"
        (is (Forall (z, body i j)) (Forall (z, body j i))) exchanged,
      impossible "no template has a quantifier over i" (is (Forall (i, Falsum)) (Forall (i, Falsum)))
        (fn h => cases Is (List.map code [list [i, j], list [j, i]]) [Forall (i, Falsum), Forall (i, Falsum)] (List.map va [[i, j], [j, i]] @ facts) h Bot
          (fn _ => fn prems => fn _ => D.impE (find_fact prems (neg (new i))) (known (new i)))),
      theorem "d(i, j) with k for i is d(k, j)" (Meta ("Su'", [k, i, code (name [i, j]), code (name [k, j])])) moved,
      impossible "i is free in d(i, j)" (Meta ("Nf'", [i, code (name [i, j])]))
        (fn h => cases Nn [i] [name [i, j]] facts h Bot (fn _ => fn prems => fn _ =>
          cases No [i] [list [i, j]] facts (find_fact prems (Meta ("No", [i, code (list [i, j])]))) Bot (fn _ => fn prems => fn _ =>
            D.impE (find_fact prems (differ i i)) (D.refl i)))),
      impossible "the name does not stay: d(i, j) does not become d(i, j)" (Meta ("Tr", [code (name [i, j]), code (name [i, j])]))
        (fn h => cases Tr [] [name [i, j], name [i, j]] (List.map va [[i, j]] @ facts) h Bot (fn _ => fn prems => fn _ =>
          cases Fm [] [name [i, j]] (List.map va [[i, j]] @ facts) (find_fact prems (Meta ("Fm", [code (name [i, j])]))) Bot
            (fn _ => fn _ => fn _ => raise BASE "possible")))]
  in
    val _ = Definitions.examples ["i", "j", "k", "z", "d"] hs all
  end
end;
