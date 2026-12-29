(* theory_chain/SetTheory/cut_operations.ML: an operation on the elements of an ordered class gives an operation on its cuts, with
   the same laws. Proved in Stage04. Load after arithmetic.ML and cuts.ML. Untrusted: each step is made by S.

   Here f, r and the order are as in cuts.ML, and o is a function on pairs, written x o y below. For the cuts a and b, the cut a o b
   has the elements that are less than x o y for some x in a and y in b. Here x and y may also be a least element of f: so the
   empty cut, which is the real number 0, needs no extra case. With + and with * for o this gives both operations on the real
   numbers. *)
structure CutOperationNames =
struct
  local
    open Terms Names ArithmeticNames CutNames Symbols
    val v = Variable
    val [a, b, f, r, u, w, x, y, z, op'] = List.map v ["op.a", "op.b", "op.f", "op.r", "op.u", "op.w", "op.x", "op.y", "op.z", "op.o"]
    fun some xs p = List.foldr (fn (Variable x, p) => Exists (x, p) | _ => raise Fail "some") p xs
  in
    fun least (f, r) x = every_in f [w] (le r (x, w))                                    (* x is at most each element of f *)
    fun in_or_least (f, r) a x = And (In (x, f), Or (In (x, a), least (f, r) x))
    fun product_of (f, r, o') (a, b) z (x, y) = And (in_or_least (f, r) a x, And (in_or_least (f, r) b y, less r (z, At o' (x, y))))
    val combined = symbol "combined" ["op.f", "op.r", "op.o", "op.a", "op.b"]
      (Class ("op.z", And (In (z, f), some [x, y] (product_of (f, r, op') (a, b) z (x, y)))))
    fun Combined (f, r, o') (a, b) = combined [f, r, o', a, b]                            (* a o b, for cuts *)
    (* the laws of the operation: its values are in f; the order of two elements can be changed; the same for brackets; it keeps the
       order; and if z is less than x o y, then also less than u o y for some u that is less than x or a least element *)
    fun closed (f, r, o') = every_in f [x, y] (In (At o' (x, y), f))
    fun commutes (f, r, o') = every_in f [x, y] (Equal (At o' (x, y), At o' (y, x)))
    fun associates (f, r, o') = every_in f [x, y, z] (Equal (At o' (At o' (x, y), z), At o' (x, At o' (y, z))))
    fun keeps_order (f, r, o') = every_in f [x, y, z] (Implies (le r (x, y), le r (At o' (x, z), At o' (y, z))))
    fun smaller (f, r, o') (x, y, z) =
      some [u] (And (In (u, f), And (Or (less r (u, x), least (f, r) u), less r (z, At o' (u, y)))))
    fun continuous (f, r, o') = every_in f [x, y, z] (Implies (less r (z, At o' (x, y)), smaller (f, r, o') (x, y, z)))
    fun operation_laws (f, r, o') = [compared (f, r), transitive (f, r), dense (f, r)] @
      List.map (fn law => law (f, r, o')) [closed, commutes, associates, keeps_order, continuous]
    (* for two operations, s for + and m for *: x * (y + z) and x * y + x * z; each of them is at most the other *)
    fun both_sides (s, m) (x, y, z) = (At m (x, At s (y, z)), At s (At m (x, y), At m (x, z)))
    fun distributes (f, r, s, m) =
      let val (one, two) = both_sides (s, m) (x, y, z) in every_in f [x, y, z] (And (le r (one, two), le r (two, one))) end
    fun neutral (f, r, o') x = And (In (x, f), every_in f [y] (Equal (At o' (y, x), y)))

    (* the theorems, for all f, r, o, a, b, c, x, y, from operation_laws (f, r, o) *)
    val operation_names = ["f", "r", "o", "a", "b", "c", "x", "y"]
    val combined_laws =
      let
        val (f, r, o', a, b, c, x, y) = (v "f", v "r", v "o", v "a", v "b", v "c", v "x", v "y")
        val (cut, both, low) = (Cut (f, r), Combined (f, r, o'), Below (f, r))
        fun chain ps q = List.foldr Implies q ps
      in
        [(* a o b is a cut *)
         chain [cut a, cut b] (cut (both (a, b))),
         chain [cut a, cut b] (Equal (both (a, b), both (b, a))),
         chain [cut a, cut b, cut c] (Equal (both (both (a, b), c), both (a, both (b, c)))),
         Implies (Inside (a, b), Inside (both (a, c), both (b, c))),
         (* the cut of a neutral element is neutral *)
         chain [cut a, neutral (f, r, o') x] (Equal (both (a, low x), a)),
         (* the cut of x o y *)
         chain [In (x, f), In (y, f)] (Equal (both (low x, low y), low (At o' (x, y))))]
      end
  end
end;

(* the assumptions operation_laws (f, r, o) for the variables f, r, o, and small steps with them. name: the name of the variable o *)
functor CutOperationRules (structure Before : STAGE03 structure S : STAGE04 where type stage03 = Before.theorem
                           val definitions : Kernel.theorem list val name : Terms.variable) =
struct
  structure Tools = Tools (structure Before = Before structure S = S val definitions = definitions)
  open Terms S Tools.Rules Tools Names ArithmeticNames CutNames CutOperationNames
  val [f, r, o', a, b, c, u, w, x, y, z] = List.map Variable ["f", "r", name, "a", "b", "c", "u", "w", "x", "y", "z"]
  val set = N.element_is_set
  fun is p th = Q.replace [] th p
  fun from p proof = discharge p (proof (assume p))
  fun every_x (x, p) th = is p (generalisation x th)
  fun part th p = by [th] p
  (* th: (all x (x in d -> (all y (y in e -> ...)))); here for terms, from the theorems that they are in d, e, ... *)
  fun on th ts = List.foldl (fn ((t, inside), th) => use inside (all_elim t th)) th ts
  val laws as [compares, goes_through, is_dense, is_closed, commuting, associating, keeping, continuing] =
    List.map assume (operation_laws (f, r, o'))
  fun le (s, t) = CutNames.le r (s, t)
  fun less (s, t) = CutNames.less r (s, t)
  fun value (s, t) = At o' (s, t)
  (* in what follows an element is a term with the theorem that it is in f *)
  fun term (t, _) = t
  fun product (s, t) = (value (term s, term t), is (In (value (term s, term t), f)) (on is_closed [s, t]))
  fun compare (s, t) = is (Or (le (term s, term t), le (term t, term s))) (on compares [s, t])
  fun through (s, t, u) =
    is (chain [le (term s, term t), le (term t, term u)] (le (term s, term u))) (on goes_through [s, t, u])
  fun less_then_le (s, t, u) one two = by [one, two, through (t, u, s)] (less (term s, term u))              (* s < t <= u *)
  fun le_then_less (s, t, u) one two = by [one, two, through (u, s, t)] (less (term s, term u))              (* s <= t < u *)
  fun to_le (s, t) one = by [one, compare (s, t)] (le (term s, term t))
  fun turned (s, t) = is (Equal (value (term s, term t), value (term t, term s))) (on commuting [s, t])
  fun keeps_left (s, s', t) one =
    use one (is (Implies (le (term s, term s'), le (value (term s, term t), value (term s', term t)))) (on keeping [s, s', t]))
  fun keeps_right (s, t, t') one = Q.replace [turned (t, s), turned (t', s)] (keeps_left (t, t', s) one)
    (le (value (term s, term t), value (term s, term t')))
  (* s <= s' and t <= t': s o t <= s' o t' *)
  fun keeps (s, s', t, t') one two =
    use (keeps_right (s', t, t') two) (use (keeps_left (s, s', t) one) (through (product (s, t), product (s', t), product (s', t'))))
  fun least x = CutOperationNames.least (f, r) x
  fun lowest (s, t) th = is (le (term s, term t)) (on th [t])                    (* from (s is a least element): s <= t *)
  fun inside a x = in_or_least (f, r) a x
  fun both (a, b) = Combined (f, r, o') (a, b)

  (* new names for bound variables, because x or y may be in the terms *)
  val [first, second] = ["some.x", "some.y"]
  fun some_products (a, b) z = Exists (first, Exists (second, product_of (f, r, o') (a, b) z (Variable first, Variable second)))
  fun in_both (a, b) z = is (Iff (In (z, both (a, b)), And (Set z, And (In (z, f), some_products (a, b) z)))) (N.member (z, both (a, b)))
  (* z in (a o b), from (inside a s), (inside b t) and (z < s o t) *)
  fun into (a, b) z (s, t) (one, two, less) =
    let
      val p = product_of (f, r, o') (a, b) (term z)
      val th = witness (s, first, Exists (second, p (Variable first, Variable second)))
        (witness (t, second, p (s, Variable second)) (by [one, two, less] (p (s, t))))
    in by [set (#2 z), #2 z, th, in_both (a, b) (term z)] (In (term z, both (a, b))) end
  (* from (z in a o b): a proof from new elements s, t with (inside a s), (inside b t), (z < s o t) *)
  fun out_of (a, b) (z, z_in) (s, t) proof =
    let
      val p = product_of (f, r, o') (a, b) z
      val th = by [z_in, in_both (a, b) z] (some_products (a, b) z)
      val (s', t') = (Variable s, Variable t)
    in take s th (fn h => take t h (fn h =>
         let val [one, two, less] = List.map (fn q => by [h] q) [inside a s', inside b t', less (z, value (s', t'))]
         in proof ((s', part one (In (s', f))), (t', part two (In (t', f)))) (one, two, less) end)) end
  fun in_f (a, b) (z, z_in) = (z, by [z_in, in_both (a, b) z] (In (z, f)))
  (* from (z < s o t): an element u, less than s or least, with (z < u o t) *)
  fun nearer u (z, s, t) one proof =
    let
      val th = use one (is (Implies (less (term z, value (term s, term t)), smaller (f, r, o') (term s, term t, term z))) (on continuing [s, t, z]))
      val u' = Variable u
    in take u th (fn h => proof (u', part h (In (u', f))) (part h (Or (less (u', term s), least u'))) (part h (less (term z, value (u', term t))))) end

  val (cut_a, cut_b, cut_c) = (Cut (f, r) a, Cut (f, r) b, Cut (f, r) c)
  fun inside_f (a, cut) x = by [all_elim x (is (Forall ("x", Implies (In (Variable "x", a), In (Variable "x", f)))) (part cut (Inside (a, f))))]
    (Implies (In (x, a), In (x, f)))
  fun down (a, cut) (s, t) t_in =                          (* (s <= t -> s in a), from (t in a) *)
    is (Implies (le (term s, t), In (term s, a))) (on (part cut (closed_down (f, r) a)) [s, (t, t_in)])

  (* s and t have the same elements, from proofs of (z in t) from (z in s), and the reverse *)
  fun same (s, t) there back =
    Q.from_elements (generalisation "z" (by [from (In (z, s)) there, from (In (z, t)) back] (Iff (In (z, s), In (z, t)))))
end;

functor CutOperations (structure Before : STAGE03 structure S : STAGE04 where type stage03 = Before.theorem
                       val definitions : Kernel.theorem list) :
sig
  (* every operation_names (chain (operation_laws (f, r, o)) p) for each p of combined_laws *)
  val combined : S.theorem list
end =
struct
  structure R = CutOperationRules (structure Before = Before structure S = S val definitions = definitions val name = "o")
  open Terms S R.Tools.Rules R.Tools Names ArithmeticNames CutNames CutOperationNames R
  (* ---- a o b is a cut ---- *)
  val is_cut =
    let
      val ab = both (a, b)
      val (known_a, known_b) = (assume cut_a, assume cut_b)
      val inside_f' = every_x ("z", Inside (ab, f)) (by [in_both (a, b) z] (Implies (In (z, ab), In (z, f))))
      val down' = is (closed_down (f, r) ab) (close ["w"] (from (In (w, f)) (fn w_f => close ["z"] (from (In (z, ab)) (fn z_in =>
        from (le (w, z)) (fn le_z => out_of (a, b) (z, z_in) ("x", "y") (fn (s, t) => fn (one, two, less) =>
          into (a, b) (w, w_f) (x, y) (one, two, le_then_less ((w, w_f), in_f (a, b) (z, z_in), product (s, t)) le_z less))))))))
      val up = is (no_greatest r ab) (close ["z"] (from (In (z, ab)) (fn z_in => out_of (a, b) (z, z_in) ("x", "y") (fn (s, t) => fn (one, two, less_xy) =>
        let val th = use less_xy (is (Implies (less (z, value (x, y)), between (f, r) (z, value (x, y)))) (on is_dense [in_f (a, b) (z, z_in), product (s, t)]))
            fun q w = And (In (w, ab), less (z, w))
        in take "w" th (fn h => is (greater r ab z) (witness (w, "w", q w) (by [h, into (a, b) (w, part h (In (w, f))) (x, y)
             (one, two, part h (less (w, value (x, y))))] (q w)))) end))))
      (* w is not in a, z is not in b: w o z is not in a o b *)
      val proper = take "w" (part known_a (not_all f a)) (fn no_a => take "z" (part known_b (not_all f b)) (fn no_b =>
        let
          val (w', z') = ((w, part no_a (In (w, f))), (z, part no_b (In (z, f))))
          val wz = product (w', z')
          fun bound (a, cut) (s, s_in) (t, no) =           (* (s <= t), from (inside a s) and (t is not in a) *)
            by [from (In (s, a)) (fn s_a => by [no, compare ((s, part s_in (In (s, f))), t), down (a, cut) (t, s) s_a] (le (s, term t))),
                from (least s) (fn th => lowest ((s, s_in), t) th), s_in] (le (s, term t))
          val no = from (In (value (w, z), ab)) (fn there => out_of (a, b) (value (w, z), there) ("x", "y") (fn (s, t) => fn (one, two, less) =>
            by [less, keeps (s, w', t, z') (bound (a, known_a) (x, one) (w', no_a)) (bound (b, known_b) (y, two) (z', no_b))] False))
          fun q t = And (In (t, f), Not (In (t, ab)))
        in is (not_all f ab) (witness (value (w, z), "x", q x) (by [#2 wz, no] (q (value (w, z))))) end))
    in given [cut_a, cut_b] (by [inside_f', down', up, proper] (Cut (f, r) ab)) end

  (* ---- the laws ---- *)
  fun swapped (a, b) z_in = out_of (a, b) (z, z_in) ("x", "y") (fn (s, t) => fn (one, two, less_xy) =>
    into (b, a) (in_f (a, b) (z, z_in)) (y, x) (two, one, Q.replace [turned (s, t)] less_xy (less (z, value (y, x)))))
  val commutative = given [cut_a, cut_b] (same (both (a, b), both (b, a)) (swapped (a, b)) (swapped (b, a)))
  (* ((a o b) o c) is inside (a o (b o c)): z < w o u with w < x o y. So z < (y o u) o x, and with v < y o u also z < v o x *)
  val to_right =
    let
      val (ab, bc) = (both (a, b), both (b, c))
    in every_x ("z", Inside (both (ab, c), both (a, bc))) (from (In (z, both (ab, c))) (fn z_in => out_of (ab, c) (z, z_in) ("w", "u") (fn (w', u') =>
      fn (one, two, less_wu) =>
        let
          val z' = in_f (ab, c) (z, z_in)
          val goal = In (z, both (a, bc))
          (* from (inside a x), (inside b y) and w <= x o y *)
          fun finish (s, t) (in_a, in_b) below_xy =
            let
              val yu = product (t, u')
              val whole = product (product (s, t), u')
              val less_whole = less_then_le (z', product (w', u'), whole) less_wu (keeps_left (w', product (s, t), u') below_xy)
              val shape = Q.transitive (is (Equal (term whole, value (term s, term yu))) (on associating [s, t, u'])) (turned (s, yu))
              val less_whole = Q.replace [shape] less_whole (less (z, value (term yu, term s)))
            in nearer "v" (z', yu, s) less_whole (fn v' => fn small => fn less_vx =>
                 let
                   val v = term v'
                   val in_bc = by [from (less (v, term yu)) (fn th => into (b, c) v' (term t, u) (in_b, two, th)), small, #2 v'] (inside bc v)
                 in into (a, bc) z' (term s, v) (in_a, in_bc, Q.replace [turned (v', s)] less_vx (less (z, value (term s, v)))) end) end
          val first = from (In (w, ab)) (fn w_in => out_of (a, b) (w, w_in) ("x", "y") (fn (s, t) => fn (in_a, in_b, less_xy) =>
            finish (s, t) (in_a, in_b) (to_le (w', product (s, t)) less_xy)))
          val second = from (least w) (fn low =>
            let fun there a = by [low, #2 w'] (inside a w)
            in finish (w', w') (there a, there b) (lowest (w', product (w', w')) low) end)
        in by [one, first, second] goal end))) end
  val order_laws = operation_laws (f, r, o')
  val names = ["a", "b", "c"]
  val associative =
    let
      val commute = close names commutative
      val right = close names to_right
      val cuts = close names is_cut
      val [ka, kb, kc] = List.map assume [cut_a, cut_b, cut_c]
      fun cut ((s, ks), (t, kt)) = (both (s, t), is (Cut (f, r) (both (s, t))) (use kt (use ks (values cuts [s, t, c]))))
      fun turn ((s, ks), (t, kt)) = is (Equal (both (s, t), both (t, s))) (use kt (use ks (values commute [s, t, c])))
      val [a', b', c'] = [(a, ka), (b, kb), (c, kc)]
      val (ab, bc) = (cut (a', b'), cut (b', c'))
      val (one, two) = (both (both (a, b), c), both (a, both (b, c)))
      (* a o (b o c) = (c o b) o a, which is inside c o (b o a) = (a o b) o c *)
      val left = Q.replace [turn (c', b'), turn (b', a')] (values right [c, b, a])
        (Inside (both (both (b, c), a), both (c, both (a, b))))
      val left = Q.replace [turn (bc, a'), turn (c', ab)] left (Inside (two, one))
      fun element (s, t) th = all_elim z (is (Forall ("z", Implies (In (z, s), In (z, t)))) th)
    in given [cut_a, cut_b, cut_c] (Q.from_elements (generalisation "z" (by [element (one, two) to_right, element (two, one) left]
         (Iff (In (z, one), In (z, two)))))) end
  val monotone = from (Inside (a, b)) (fn a_in_b => every_x ("z", Inside (both (a, c), both (b, c))) (from (In (z, both (a, c))) (fn z_in =>
    out_of (a, c) (z, z_in) ("x", "y") (fn (s, t) => fn (one, two, less_xy) =>
      into (b, c) (in_f (a, c) (z, z_in)) (x, y)
        (by [one, all_elim x (is (Forall ("x", Implies (In (x, a), In (x, b)))) a_in_b)] (inside b x), two, less_xy)))))

  (* ---- the cuts of elements ---- *)
  fun low y = Below (f, r) y
  fun in_low (x, y) = is (Iff (In (x, low y), And (Set x, And (In (x, f), less (x, y))))) (N.member (x, low y))
  (* from (inside (low t) s): s <= t *)
  fun at_most (s, t) th = by [from (In (term s, low (term t))) (fn h => to_le (s, t) (by [h, in_low (term s, term t)] (less (term s, term t)))),
    from (least (term s)) (lowest (s, t)), th] (le (term s, term t))
  (* from (s < t or s is least): (inside (low t) s) *)
  fun is_inside (s, t) th = by [th, #2 s, set (#2 s), in_low (term s, term t)] (inside (low (term t)) (term s))
  val neutral_cut =
    let
      val unit = neutral (f, r, o') x
      val known = assume unit
      val x' = (x, part known (In (x, f)))
      val known_a = assume cut_a
      fun alone t = is (Equal (value (term t, x), term t)) (on (part known (every_in f [Variable "op.y"] (Equal (value (Variable "op.y", x), Variable "op.y")))) [t])
      val there = fn z_in => out_of (a, low x) (z, z_in) ("u", "w") (fn (u', w') => fn (one, two, less_uw) =>
        let
          val z' = in_f (a, low x) (z, z_in)
          val less_u = less_then_le (z', product (u', w'), u') less_uw
            (Q.replace [alone u'] (keeps_right (u', w', x') (at_most (w', x') two)) (le (value (u, w), u)))
        in by [one, from (In (u, a)) (fn u_in => use (to_le (z', u') less_u) (down (a, known_a) (z', u) u_in)),
               from (least u) (fn th => by [less_u, lowest (u', z') th] (In (z, a)))] (In (z, a)) end)
      val back = fn z_in =>
        let val z' = (z, use z_in (inside_f (a, known_a) z))
        in take "u" (is (greater r a z) (on (part known_a (no_greatest r a)) [(z, z_in)])) (fn h =>
          let
            val u_in = part h (In (u, a))
            val u' = (u, use u_in (inside_f (a, known_a) u))
            val less_xu = Q.replace [Q.transitive (turned (x', u')) (alone u')] (part h (less (z, u))) (less (z, value (x, u)))
          in nearer "v" (z', x', u') less_xu (fn v' => fn small => fn less_vu =>
               into (a, low x) z' (u, term v') (by [u_in, #2 u'] (inside a u), is_inside (v', x') small,
                 Q.replace [turned (v', u')] less_vu (less (z, value (u, term v'))))) end) end
    in given [cut_a, unit] (same (both (a, low x), a) there back) end
  val cut_of_value =
    let
      val (x', y') = ((x, assume (In (x, f))), (y, assume (In (y, f))))
      val xy = product (x', y')
      val there = fn z_in => out_of (low x, low y) (z, z_in) ("u", "w") (fn (u', w') => fn (one, two, less_uw) =>
        let val z' = in_f (low x, low y) (z, z_in)
            val less_xy = less_then_le (z', product (u', w'), xy) less_uw (keeps (u', x', w', y') (at_most (u', x') one) (at_most (w', y') two))
        in by [less_xy, #2 z', set (#2 z'), in_low (z, term xy)] (In (z, low (term xy))) end)
      val back = fn z_in =>
        let
          val z' = (z, by [z_in, in_low (z, term xy)] (In (z, f)))
          val less_xy = by [z_in, in_low (z, term xy)] (less (z, term xy))
        in nearer "u" (z', x', y') less_xy (fn u' => fn small => fn less_uy =>
             nearer "w" (z', y', u') (Q.replace [turned (u', y')] less_uy (less (z, value (y, u)))) (fn w' => fn small' => fn less_wu =>
               into (low x, low y) z' (u, w) (is_inside (u', x') small, is_inside (w', y') small',
                 Q.replace [turned (w', u')] less_wu (less (z, value (u, w)))))) end
    in given [In (x, f), In (y, f)] (same (both (low x, low y), low (term xy)) there back) end

  val combined = ListPair.mapEq (fn (p, th) => close operation_names (given order_laws (is p th)))
    (combined_laws, [is_cut, commutative, associative, monotone, neutral_cut, cut_of_value])
end;
