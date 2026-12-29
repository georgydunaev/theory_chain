(* theory_chain/SetTheory/bounds.ML: least upper bounds for families of real numbers, also negative ones, proved in Stage04. Load after
   signed.ML. Untrusted: each step is made by S.

   A family is a class k of indices and a class h of pairs; its members are the classes {x | (j, x) in h} for j in k, as in cuts.ML.
   Let x be one member. The positive parts of the numbers (member - x) are a family of cuts, and its union is a cut u. Then x + u
   is the least upper bound. *)
structure BoundNames =
struct
  local
    open Terms Names CutNames SignedNames
    val v = Variable
    val (j, c, l) = (v "lub.j", v "lub.c", v "lub.l")
    fun chain ps q = List.foldr Implies q ps
  in
    fun every_member (k, h) p = Forall ("lub.j", Implies (In (j, k), p (Section (h, j))))
    fun upper_bound system (k, h) t = every_member (k, h) (fn x => AtMostSigned system (x, t))
    fun least_upper_bound system (k, h) t = And (IsSigned system t, And (upper_bound system (k, h) t,
      Forall ("lub.c", chain [IsSigned system c, upper_bound system (k, h) c] (AtMostSigned system (t, c)))))
    (* for all k, h, b: a family that has a member and an upper bound b has a least upper bound *)
    val bound_names = ["k", "h", "b"]
    fun bound_law system =
      let val (family, b) = ((v "k", v "h"), v "b")
      in chain [Exists ("lub.j", In (j, v "k")), every_member family (IsSigned system), IsSigned system b, upper_bound system family b]
           (Exists ("lub.l", least_upper_bound system family l)) end
  end
end;

functor SignedBounds (structure Before : STAGE03 structure S : STAGE04 where type stage03 = Before.theorem
                      val definitions : Kernel.theorem list) :
sig
  val general : S.theorem                                  (* every system_names (chain (signed_premises variables) (every bound_names bound_law)) *)
end =
struct
  structure Numbers = SignedCuts (structure Before = Before structure S = S val definitions = definitions)
  open Numbers BoundNames
  fun is_signed t = IsSigned k t
  fun sum (t, t') = SignedSum k (t, t')
  val of_cut = SignedOf k
  val zero_term = signed_term (Zero, Zero)

  (* ---- the positive part of a number ---- *)
  (* below, a law is closed: for all x, y, z with a sign. To use it, give the terms with the theorems that they have a sign *)
  fun signed_law xs p proof = close xs (for_signed xs p proof)
  fun at_signed law ts p = is p (List.foldl (fn ((_, t_in), th) => fit t_in th) (values law (List.map #1 ts)) ts)
  val known = known8 @ [at_e, at_g]
  val (a', b') = ((a, at_a), (b, at_b))
  val (part, other) = (minus (a, b), minus (b, a))         (* the parts of the pair (a, b), which is "first" *)
  val (p1, p3) = (plus_part (a, b), plus_part (c, d))
  fun part_is_empty h = follow [use h (minus_empty [b', a']), empty]                       (* from (a is inside b) *)
  fun other_is_empty h = follow [use h (minus_empty [a', b']), empty]                      (* from (b is inside a) *)
  fun inside_through (s1, s2, s3) one two = is (Inside (s1, s3)) (through (s1, s2, s3) one two)
  val part_is_cut = signed_law ["x"] (cut (Plus_part x)) (fn goal => is goal (Q.replace [turned p1] (hd in1) (cut (Plus_part first))))
  (* x is at most its positive part: a is inside a + (b - a) = (a - b) + b *)
  val below_part = signed_law ["x"] (le (x, of_cut (Plus_part x))) (fn goal =>
    let
      val th = Q.replace [turned balance1] (adds known (A, P')) (Inside (a, t (B ++ P)))
      val th = Q.replace [equation known (A, A ++ Zero), equation known (B ++ P, P ++ B)] th (Inside (t (A ++ Zero), t (P ++ B)))
      val th = by [signed_order known (V (A, B), V (P, Zero)), th] (le (first, of_cut part))
    in is goal (Q.replace [turned p1] th (le (first, of_cut (Plus_part first)))) end)
  val part_is_all = signed_law ["x"] (Implies (le (zero_term, x), Equal (of_cut (Plus_part x), x))) (fn goal =>
    is goal (from (le (zero_term, first)) (fn h =>
      let
        val h = by [signed_order known (nothing, V (A, B)), h] (Inside (t (Zero ++ B), t (A ++ Zero)))
        val h = Q.replace [equation known (Zero ++ B, B), equation known (A ++ Zero, A)] h (Inside (b, a))
      in follow [Q.equal [p1, turned (other_is_empty h)] (of_cut (Plus_part first), signed_term (P, P')), turned as_parts] end)))
  val part_keeps_order = signed_law ["x", "y"] (Implies (le (x, y), Inside (Plus_part x, Plus_part y))) (fn goal =>
    is goal (from (le (first, second)) (fn h =>
      let
        val whole = Inside (t P, t R)
        val h = Q.replace parts_here h (Inside (t (P ++ R'), t (R ++ P')))
        val one = from (Inside (b, a)) (fn h' =>
          let val h = Q.replace [other_is_empty h'] h (Inside (t (P ++ R'), t (R ++ Zero)))
              val h = Q.replace [equation known (R ++ Zero, R)] h (Inside (t (P ++ R'), t R))
          in inside_through (t P, t (P ++ R'), t R) (adds known (P, R')) h end)
        val two = from (Inside (a, b)) (fn h' =>
          let val th = Q.replace [equation known (Zero ++ R, R)] (adds known (Zero, R)) (Inside (t Zero, t R))
          in Q.replace [turned (part_is_empty h')] th whole end)
      in Q.replace [turned p1, turned p3] (by [one, two, compare (a', b')] whole) (Inside (Plus_part first, Plus_part second)) end)))

  (* ---- differences and sums with a sign ---- *)
  fun shift (t, t') = sum (t, Negative t')                 (* t - t' *)
  val shift_signed = signed_law ["x", "y"] (is_signed (shift (x, y))) (sign_law (Add (x', Neg y')))
  val sum_signed = signed_law ["x", "y"] (is_signed (sum (x, y))) (sign_law (Add (x', y')))
  val negative_signed = signed_law ["x"] (is_signed (Negative x)) (sign_law (Neg x'))
  val shift_back = signed_law ["x", "y"] (Equal (sum (shift (x, y), y), x)) (equal_law (Add (Add (x', Neg y'), y'), x'))
  val nothing_shifted = signed_law ["x"] (Equal (shift (x, x), zero_term)) (equal_law (Add (x', Neg x'), nothing))
  val keeps = signed_law ["x", "y", "z"] (Implies (le (x, y), le (sum (x, z), sum (y, z)))) keeps_sum_law
  val goes_on = signed_law ["x", "y", "z"] (chain [le (x, y), le (y, z)] (le (x, z))) transitive_law
  fun signed_of (t, t_in) = (of_cut t, let
      fun body (s', t') = And (cut s', And (cut t', Equal (of_cut t, Signed k (s', t'))))
      val th = by [t_in, #2 zero', Q.reflexive (of_cut t)] (body (t, #1 zero'))
    in is (is_signed (of_cut t)) (witness (t, "sign.a", Exists ("sign.b", body (Variable "sign.a", Variable "sign.b")))
         (witness (#1 zero', "sign.b", body (t, Variable "sign.b")) th)) end)
  fun shift' (t, t') = (shift (#1 t, #1 t'), at_signed shift_signed [t, t'] (is_signed (shift (#1 t, #1 t'))))
  fun sum' (t, t') = (sum (#1 t, #1 t'), at_signed sum_signed [t, t'] (is_signed (sum (#1 t, #1 t'))))
  fun part' t = (Plus_part (#1 t), at_signed part_is_cut [t] (cut (Plus_part (#1 t))))
  fun keep (t, t', u) th = use th (at_signed keeps [t, t', u] (Implies (le (#1 t, #1 t'), le (sum (#1 t, #1 u), sum (#1 t', #1 u)))))
  fun step (t, t', u) one two = use two (use one (at_signed goes_on [t, t', u] (chain [le (#1 t, #1 t'), le (#1 t', #1 u)] (le (#1 t, #1 u)))))
  (* the order of cuts, for cuts s and t *)
  val cuts_order = cuts ["a", "b"] (order_of_cuts (Iff (le (of_cut a, of_cut b), Inside (a, b))))
  fun order_from (s, t) th = by [is (Iff (le (of_cut (#1 s), of_cut (#1 t)), Inside (#1 s, #1 t))) (on_cuts cuts_order [s, t]), th] (le (of_cut (#1 s), of_cut (#1 t)))

  (* ---- the family, for the variables k and h, and its member x ---- *)
  val (index, h, j) = (Variable "k", Variable "h", Variable "j")
  val x = Variable "base"                                  (* in_pairs of relations.ML needs the name x itself *)
  fun member j = Section (h, j)
  val (all_signed, bounded) = (every_member (index, h) is_signed, upper_bound k (index, h))
  (* the positive parts of (member - x) as a family of cuts *)
  fun part_of j = Plus_part (shift (member j, x))
  (* Pairs chooses names as v0 for its variables, and such a name may be bound inside Section (h, j). So j is only used in an equation *)
  fun shifted_body (j, z) i = And (Equal (i, j), And (In (i, index), In (z, part_of i)))
  fun in_shifted (j, z) = Exists ("lub.i", shifted_body (j, z) (Variable "lub.i"))
  val parameters = [index, h, x, f, r, s]
  val shifted = Pairs parameters in_shifted
  val pairs = X.in_pairs parameters in_shifted
  val shifted_member = from (In (j, index)) (fn j_in => Q.from_elements (generalisation "z"
    (let
       val section = is (Iff (In (z, Section (shifted, j)), And (Set z, In (Ordered (j, z), shifted)))) (N.member (z, Section (shifted, j)))
       val inside = at [j, z] pairs (chain [Set j, Set z] (Iff (In (Ordered (j, z), shifted), in_shifted (j, z))))
       val there = from (in_shifted (j, z)) (fn h => take "i.new" h (fn h =>
         let val i = Variable "i.new"
         in Q.replace [by [h] (Equal (i, j))] (by [h] (In (z, part_of i))) (In (z, part_of j)) end))
       val back = from (In (z, part_of j)) (fn h => is (in_shifted (j, z)) (witness (j, "lub.i", shifted_body (j, z) (Variable "lub.i"))
         (by [Q.reflexive j, j_in, h] (shifted_body (j, z) j))))
     in by [section, inside, there, back, N.element_is_set j_in, from (In (z, part_of j)) N.element_is_set]
          (Iff (In (z, Section (shifted, j)), In (z, part_of j))) end)))
  (* the laws of families from cuts.ML. each p: p for all members of the shifted family, from a proof for j in k *)
  fun each p proof = is (CutNames.each (index, shifted) p) (close ["j"] (from (In (j, index)) (fn j_in =>
    Q.replace [turned (use j_in shifted_member)] (proof j_in) (p (Section (shifted, j))))))
  val union = Union (index, shifted)
  fun family_law n b = values (List.nth (CutLaws.cuts, n)) [f, r, a, b, shifted, index, x, y]

  val general =
    let
      val signed_family = assume all_signed
      val x_in = (x, assume (is_signed x))
      fun signed_member j j_in = (member j, use j_in (is (Implies (In (j, index), is_signed (member j))) (all_elim j signed_family)))
      val (b_in, b_above) = ((b, assume (is_signed b)), assume (bounded b))
      (* x is a member, so x is at most each upper bound *)
      val x_member = assume (Exists ("lub.j", And (In (Variable "lub.j", index), Equal (x, member (Variable "lub.j")))))
      fun at_bound t above j j_in = use j_in (is (Implies (In (j, index), le (member j, t))) (all_elim j above))
      fun x_below t above = take "i.new" x_member (fn h =>
        let val i = Variable "i.new"
            val e = by [h] (Equal (x, member i))
        in Q.replace [turned e] (at_bound t above i (by [h] (In (i, index)))) (le (x, t)) end)
      (* for an upper bound t: the parts of the members are inside the part of t - x *)
      fun parts_inside (t, t_in) above j j_in =
        let val m = signed_member j j_in
            val less = keep (m, (t, t_in), (Negative x, at_signed negative_signed [x_in] (is_signed (Negative x)))) (at_bound t above j j_in)
            val (one, two) = (shift' (m, x_in), shift' ((t, t_in), x_in))
        in use less (at_signed part_keeps_order [one, two] (Implies (le (#1 one, #1 two), Inside (Plus_part (#1 one), Plus_part (#1 two))))) end
      val each_is_cut = each cut (fn j_in => #2 (part' (shift' (signed_member j j_in, x_in))))
      fun all_inside t above = let val whole = part' (shift' (t, x_in))
        in (whole, each (fn c => Inside (c, #1 whole)) (parts_inside t above j)) end
      val union_cut =
        let val (whole, inside) = all_inside b_in b_above
        in (union, is (cut union) (fit inside (fit (#2 whole) (fit each_is_cut (family_law 0 (#1 whole)))))) end
      val u = signed_of union_cut
      val bound = sum' (u, x_in)                           (* u + x *)
      fun back t = at_signed shift_back [t, x_in] (Equal (sum (shift (#1 t, x), x), #1 t))
      (* member = (member - x) + x <= (its part) + x <= u + x *)
      val above = is (bounded (#1 bound)) (close ["j"] (from (In (j, index)) (fn j_in =>
        let
          val m = signed_member j j_in
          val moved = shift' (m, x_in)
          val p = part' moved
          val inside = is (Implies (In (j, index), Inside (Section (shifted, j), union))) (all_elim j (is (CutNames.each (index, shifted) (fn c => Inside (c, union))) (family_law 1 b)))
          val inside = Q.replace [use j_in shifted_member] (use j_in inside) (Inside (#1 p, union))
          val one = at_signed below_part [moved] (le (#1 moved, of_cut (#1 p)))
          val th = step (moved, signed_of p, u) one (order_from (p, union_cut) inside)
        in Q.replace [back m] (keep (moved, u, x_in) th) (le (#1 m, #1 bound)) end)))
      (* for an upper bound c: u <= (the part of c - x) = c - x, because x <= c *)
      val least = from (is_signed c) (fn c_in => from (bounded c) (fn c_above =>
        let
          val c' = (c, c_in)
          val moved = shift' (c', x_in)
          val (whole, inside) = all_inside c' c_above
          val inside = is (Inside (union, #1 whole)) (fit inside (family_law 2 (#1 whole)))
          val minus_x = (Negative x, at_signed negative_signed [x_in] (is_signed (Negative x)))
          val positive = Q.replace [at_signed nothing_shifted [x_in] (Equal (shift (x, x), zero_term))] (keep (x_in, c', minus_x) (x_below c c_above))
            (le (zero_term, #1 moved))
          val same = use positive (at_signed part_is_all [moved] (Implies (le (zero_term, #1 moved), Equal (of_cut (#1 whole), #1 moved))))
          val th = Q.replace [same] (order_from (union_cut, whole) inside) (le (#1 u, #1 moved))
        in Q.replace [back c'] (keep (u, moved, x_in) th) (le (#1 bound, c)) end))
      val least = close ["c"] least
      fun q t = least_upper_bound k (index, h) t
      val parts = [#2 bound, above, is (Forall ("lub.c", chain [is_signed (Variable "lub.c"), bounded (Variable "lub.c")] (le (#1 bound, Variable "lub.c")))) least]
      val goal = Exists ("lub.l", q (Variable "lub.l"))
      val th = witness (#1 bound, "lub.l", q (Variable "lub.l")) (by parts (q (#1 bound)))
      (* any member for x *)
      val hyp = statement x_member
      val law = close ["base"] (discharge (is_signed x) (discharge hyp th))
      val some = Exists ("lub.j", In (Variable "lub.j", index))
      val th = take "j" (assume some) (fn j_in =>
        let
          val m = signed_member j j_in
          fun body j' = And (In (j', index), Equal (member j, member j'))
          val here = witness (j, "lub.j", body (Variable "lub.j")) (by [j_in, Q.reflexive (member j)] (body j))
        in is goal (fit here (fit (#2 m) (all_elim (member j) law))) end)
      val th = given [some, all_signed, is_signed b, bounded b] th
    in close system_names (given (signed_premises k) (close bound_names (is (bound_law k) th))) end
end;

functor RealBounds (structure Before : STAGE03 structure S : STAGE04 where type stage03 = Before.theorem
                    val definitions : Kernel.theorem list) :
sig
  val real_numbers : S.theorem                             (* every bound_names (bound_law reals) *)
end =
struct
  structure Subtracted = Subtraction (structure Before = Before structure S = S val definitions = definitions)
  structure Bounds = SignedBounds (structure Before = Before structure S = S val definitions = definitions)
  structure Tools = Tools (structure Before = Before structure S = S val definitions = definitions)
  open Terms S Tools SignedNames BoundNames
  fun is p th = Q.replace [] th p
  fun fit h th = case statement th of Implies (p, _) => use (if statement h = p then h else is p h) th | _ => raise Fail "fit"
  val real_numbers =
    let val {f, r, s, m, n, i} = SignedNames.reals
    in is (List.foldr Forall (bound_law SignedNames.reals) bound_names) (List.foldl (fn (h, th) => fit h th) (values Bounds.general [f, r, s, m, n, i])
         (Subtracted.fractions @ Subtracted.product_of_fractions @ [Subtracted.fractions_distribute])) end
end;
