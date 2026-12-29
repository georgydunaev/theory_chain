(* theory_chain/SetTheory/reciprocal.ML: the cut 1 / a for a cut a, with a * (1 / a) = 1 if a is not empty, proved in Stage04. Load
   after cut_difference.ML and distributive.ML. Untrusted: each step is made by S.

   f, r, s, m are an ordered class with + and *, as in distributive.ML, n and i are its 0 and 1. 1 / a has the elements z with
   z * w < 1 for some w that is not in a. For the empty cut, which is 0, the class 1 / a is empty too. *)
structure ReciprocalNames =
struct
  local
    open Terms Names ArithmeticNames CutNames CutOperationNames CutDifferenceNames Symbols
    val [a, f, r, m, i, u, w, x, z] = List.map Variable ["op.a", "op.f", "op.r", "op.m", "op.i", "op.u", "op.v", "op.x", "op.z"]
    fun some (Variable x, p) = Exists (x, p) | some _ = raise Fail "some"
    val inverse = symbol "inverse" ["op.f", "op.r", "op.m", "op.i", "op.a"]
      (Class ("op.z", And (In (z, f), And (some (u, In (u, a)), some (w, And (In (w, f), And (Not (In (w, a)), less r (At m (z, w), i))))))))
    fun chain ps q = List.foldr Implies q ps
  in
    fun Inverse (f, r, m, i) a = inverse [f, r, m, i, a]                                   (* 1 / a, and 0 if a is 0 *)
    (* for a positive x there is z so that x * z has the same value as 1 *)
    fun reciprocal_of (f, r, m, i) x = some (z, And (In (z, f), And (le r (At m (x, z), i), le r (i, At m (x, z)))))
    fun reciprocals (f, r, m, i) = every_in f [x] (Implies (positive (f, r) x, reciprocal_of (f, r, m, i) x))
    fun reciprocal_premises (f, r, s, m, n, i) = difference_premises (f, r, s, n) @ operation_laws (f, r, m) @
      [neutral (f, r, m) i, distributes (f, r, s, m), positive (f, r) i, reciprocals (f, r, m, i)]
    (* the theorems, for all f, r, s, m, n, i, a, from reciprocal_premises (f, r, s, m, n, i) *)
    val reciprocal_names = ["f", "r", "s", "m", "n", "i", "a"]
    val reciprocal_laws =
      let
        val [f, r, s, m, n, i, a] = List.map Variable reciprocal_names
        val (cut, inv) = (Cut (f, r), Inverse (f, r, m, i))
      in
        [Implies (cut a, cut (inv a)),
         Equal (inv EmptyClass, EmptyClass),
         chain [cut a, Not (Equal (a, EmptyClass))] (Equal (Combined (f, r, m) (a, inv a), Below (f, r) i)),
         Not (Equal (Below (f, r) i, EmptyClass))]
      end
  end
end;

functor CutReciprocals (structure Before : STAGE03 structure S : STAGE04 where type stage03 = Before.theorem
                        val definitions : Kernel.theorem list) :
sig
  (* every reciprocal_names (chain (reciprocal_premises (f, r, s, m, n, i)) p) for each p of reciprocal_laws *)
  val reciprocals : S.theorem list
end =
struct
  structure Differences = CutDifferences (structure Before = Before structure S = S val definitions = definitions)
  structure Sum = CutOperationRules (structure Before = Before structure S = S val definitions = definitions val name = "s")
  structure Product = CutOperationRules (structure Before = Before structure S = S val definitions = definitions val name = "m")
  open Terms S Sum.Tools.Rules Sum.Tools Names ArithmeticNames CutNames CutOperationNames CutDifferenceNames ReciprocalNames
  val [f, r, s, m, n, i, a, u, v, w, x, y, z] = List.map Variable ["f", "r", "s", "m", "n", "i", "a", "u", "v", "w", "x", "y", "z"]
  val (is, from, less, le, on) = (Sum.is, Sum.from, Sum.less, Sum.le, Sum.on)
  val (lowest, compare, through, less_then_le) = (Sum.lowest, Sum.compare, Sum.through, Sum.less_then_le)
  fun least x = CutOperationNames.least (f, r) x
  fun pos x = positive (f, r) x
  fun part h p = by [h] p
  val times = Product.product
  val plus = Sum.product
  val all = reciprocal_premises (f, r, s, m, n, i)
  val premises = List.map assume all
  fun fit h th = case statement th of
      Implies (p, _) => use (if statement h = p then h else is p h) th | _ => raise Fail "fit"
  fun find p = case List.find (fn th => statement th = p) premises of SOME th => th | NONE => raise Fail "reciprocal: an unknown premise"
  val (is_zero, is_one, n_least, one_pos) = (find (neutral (f, r, s) n), find (neutral (f, r, m) i), find (least n), find (pos i))
  val (growing, with_room, distributing, has_reciprocal) =
    (find (grows (f, r, s)), find (has_room (f, r, s)), find (distributes (f, r, s, m)), find (reciprocals (f, r, m, i)))
  val (n', i') = ((n, part is_zero (In (n, f))), (i, part is_one (In (i, f))))
  fun alone (value, unit, is_unit) x = is (Equal (value (#1 x, unit), #1 x))
    (on (part is_unit (every_in f [Variable "op.y"] (Equal (value (Variable "op.y", unit), Variable "op.y")))) [x])
  val plus_zero = alone (Sum.value, n, is_zero)            (* x + 0 = x *)
  val times_one = alone (Product.value, i, is_one)         (* x * 1 = x *)
  fun itself x = by [compare (x, x)] (le (#1 x, #1 x))
  fun grow (x, y) y_pos = use y_pos (is (Implies (pos (#1 y), less (#1 x, #1 (plus (x, y))))) (on growing [x, y]))
  fun associate (x, y, z) = is (Equal (#1 (times (times (x, y), z)), #1 (times (x, times (y, z))))) (on Product.associating [x, y, z])
  fun sum_inside (x, y, z) =                               (* x * y + x * z <= x * (y + z) *)
    let val (one, two) = both_sides (s, m) (#1 x, #1 y, #1 z)
    in part (is (And (le (one, two), le (two, one))) (on distributing [x, y, z])) (le (two, one)) end
  (* t is least, from s <= t: s is least *)
  fun below_least (s, t) less_st low =
    is (least (#1 s)) (close ["some.w"] (from (In (Variable "some.w", f)) (fn w_f =>
      use (lowest (t, (Variable "some.w", w_f)) low) (use less_st (through (s, t, (Variable "some.w", w_f)))))))
  (* x < y: y is positive *)
  fun greater_positive (x, y) less_xy = by [less_xy, from (least (#1 y)) (lowest (y, x))] (pos (#1 y))

  (* ---- products of elements ---- *)
  val [x', y'] = List.map (fn t => (t, assume (In (t, f)))) [x, y]
  fun for_xy th = close ["x"] (discharge (In (x, f)) (close ["y"] (discharge (In (y, f)) th)))
  (* x * n is least: x * n + x * n <= x * (n + n) = x * n *)
  val times_zero = close ["x"] (discharge (In (x, f))
    (let val w' = times (x', n')
         val th = Q.replace [plus_zero n'] (sum_inside (x', n', n')) (le (#1 (plus (w', w')), #1 w'))
     in by [th, from (pos (#1 w')) (grow (w', w'))] (least (#1 w')) end))
  (* y is least: x * y is least *)
  fun times_least (x, y) low =
    below_least (times (x, y), times (x, n')) (Product.keeps_right (x, y, n') (lowest (y, n') low)) (is (least (#1 (times (x, n')))) (on times_zero [x]))
  fun take_reciprocal u x x_pos proof =
    take u (use x_pos (is (Implies (pos (#1 x), reciprocal_of (f, r, m, i) (#1 x))) (on has_reciprocal [x]))) (fn h =>
      let val u' = (Variable u, part h (In (Variable u, f)))
      in proof u' (part h (le (#1 (times (x, u')), i))) (part h (le (i, #1 (times (x, u'))))) end)
  (* the product of positive elements is positive: x = x * 1 <= x * (y * u) = u * (x * y) *)
  val product_positive = for_xy (given [pos x, pos y] (take_reciprocal "u" y' (assume (pos y)) (fn u' => fn _ => fn above =>
    let
      val xy = times (x', y')
      val low = Q.replace [times_one x'] (Product.keeps_right (x', i', times (y', u')) above) (le (x, #1 (times (x', times (y', u')))))
      val shape = Q.transitive (Q.symmetric (associate (x', y', u'))) (Product.turned (xy, u'))
      val low = Q.replace [shape] low (le (x, #1 (times (u', xy))))
      val no = from (least (#1 xy)) (fn h => below_least (x', times (u', xy)) low (times_least (u', xy) h))
    in by [no, assume (pos x)] (pos (#1 xy)) end)))
  fun positive_product (x, y) x_pos y_pos = use y_pos (use x_pos (is (chain [pos (#1 x), pos (#1 y)] (pos (#1 (times (x, y))))) (on product_positive [x, y])))
  (* for a positive y there is q so that q * y has the same value as x *)
  fun quotient_body (x, y) q = And (In (q, f), And (le (Product.value (q, y), x), le (x, Product.value (q, y))))
  val quotient = for_xy (from (pos y) (fn y_pos => take_reciprocal "u" y' y_pos (fn u' => fn below => fn above =>
    let
      val q' = times (x', u')
      val shape = Q.transitive (associate (x', u', y')) (Q.equal [Product.turned (u', y')] (#1 (times (x', times (u', y'))), #1 (times (x', times (y', u')))))
      val back = Q.symmetric shape
      val one = Q.replace [times_one x'] (Product.keeps_right (x', times (y', u'), i') below) (le (#1 (times (x', times (y', u'))), x))
      val two = Q.replace [times_one x'] (Product.keeps_right (x', i', times (y', u')) above) (le (x, #1 (times (x', times (y', u')))))
      val one = Q.replace [back] one (le (#1 (times (q', y')), x))
      val two = Q.replace [back] two (le (x, #1 (times (q', y'))))
    in witness (#1 q', "some.q", quotient_body (x, y) (Variable "some.q")) (by [#2 q', one, two] (quotient_body (x, y) (#1 q'))) end)))
  fun take_quotient q (x, y) y_pos proof =
    let val body = quotient_body (#1 x, #1 y)
        val q' = Variable q
    in take q (use y_pos (is (Implies (pos (#1 y), Exists ("some.q", body (Variable "some.q")))) (on quotient [x, y]))) (fn h =>
         let val q'' = (q', part h (In (q', f)))
         in proof q'' (part h (le (#1 (times (q'', y)), #1 x))) (part h (le (#1 x, #1 (times (q'', y))))) end) end
  fun take_between t (x, y) less_xy proof =
    take t (use less_xy (is (Implies (less (#1 x, #1 y), between (f, r) (#1 x, #1 y))) (on Sum.is_dense [x, y]))) (fn h =>
      let val t' = Variable t in proof (t', part h (In (t', f))) (part h (less (#1 x, t'))) (part h (less (t', #1 y))) end)

  (* ---- 1 / a ---- *)
  val cut_a = Cut (f, r) a
  val known_a = assume cut_a
  val inv = Inverse (f, r, m, i) a
  val some_in = Exists ("some.u", In (Variable "some.u", a))
  fun outside z w = And (In (w, f), And (Not (In (w, a)), less (Product.value (z, w), i)))
  fun some_out z = Exists ("some.w", outside z (Variable "some.w"))
  fun in_inverse z = is (Iff (In (z, inv), And (Set z, And (In (z, f), And (some_in, some_out z))))) (N.member (z, inv))
  fun to_inverse nonempty (z, z_f) w' w_out less_zw =
    by [N.element_is_set z_f, z_f, nonempty, in_inverse z,
      witness (#1 w', "some.w", outside z (Variable "some.w")) (by [#2 w', w_out, less_zw] (outside z (#1 w')))] (In (z, inv))
  fun of_inverse (z, z_in) w proof =
    let val w' = Variable w
    in take w (by [z_in, in_inverse z] (some_out z)) (fn h =>
         proof (z, by [z_in, in_inverse z] (In (z, f))) (w', part h (In (w', f))) (part h (Not (In (w', a)))) (part h (less (Product.value (z, w'), i)))) end
  fun element (x, x_in) = (x, use x_in (Sum.inside_f (a, known_a) x))
  (* y <= x, from (inside a y) and (x not in a) *)
  fun under (x, y) x_out y_in =
    by [y_in, x_out, from (In (#1 y, a)) (fn th => by [x_out, Sum.down (a, known_a) (x, #1 y) th, compare (x, y)] (le (#1 y, #1 x))),
      from (least (#1 y)) (lowest (y, x))] (le (#1 y, #1 x))
  (* from (some element is in a): a proof from a positive p in a *)
  fun take_positive p nonempty proof =
    take "in.a" nonempty (fn v_in =>
      let val v = Variable "in.a"
      in take p (is (greater r a v) (on (part known_a (no_greatest r a)) [(v, v_in)])) (fn h =>
           let val p_in = part h (In (Variable p, a))
               val p' = element (Variable p, p_in)
           in proof p' p_in (greater_positive (element (v, v_in), p') (part h (less (v, Variable p)))) end) end)
  (* an element that is not in a is positive *)
  fun outside_positive nonempty w' w_out =
    take "some.v" nonempty (fn v_in =>
      let val v' = element (Variable "some.v", v_in)
      in by [w_out, from (least (#1 w')) (fn low => use (lowest (w', v') low) (Sum.down (a, known_a) (w', #1 v') v_in))] (pos (#1 w')) end)

  val inverse_is_cut = from cut_a (fn _ =>
    let
      val inside_f' = Sum.every_x ("z", Inside (inv, f)) (by [in_inverse z] (Implies (In (z, inv), In (z, f))))
      fun nonempty z z_in = by [z_in, in_inverse z] some_in
      val down' = is (closed_down (f, r) inv) (close ["x"] (from (In (x, f)) (fn x_f => close ["z"] (from (In (z, inv)) (fn z_in =>
        from (le (x, z)) (fn less_z => of_inverse (z, z_in) "w" (fn z' => fn w' => fn w_out => fn less_zw =>
          to_inverse (nonempty z z_in) (x, x_f) w' w_out
            (Sum.le_then_less (times ((x, x_f), w'), times (z', w'), i') (Product.keeps_left ((x, x_f), z', w') less_z) less_zw))))))))
      (* z * w < t < 1 and q * w = t: then z < q *)
      val up = is (no_greatest r inv) (close ["z"] (from (In (z, inv)) (fn z_in => of_inverse (z, z_in) "w" (fn z' => fn w' => fn w_out => fn less_zw =>
        take_between "t" (times (z', w'), i') less_zw (fn t' => fn less_t => fn t_less =>
          take_quotient "q" (t', w') (outside_positive (nonempty z z_in) w' w_out) (fn q' => fn below => fn above =>
            let
              val q_in = to_inverse (nonempty z z_in) q' w' w_out (Sum.le_then_less (times (q', w'), t', i') below t_less)
              val less_q = by [from (le (#1 q', z)) (fn h => use (Product.keeps_left (q', z', w') h) (use above (through (t', times (q', w'), times (z', w'))))), less_t]
                (less (z, #1 q'))
              fun q x = And (In (x, inv), less (z, x))
            in is (greater r inv z) (witness (#1 q', "x", q x) (by [q_in, less_q] (q (#1 q')))) end))))))
      val goal = not_all f inv
      fun q x = And (In (x, f), Not (In (x, inv)))
      val without = from (Not some_in) (fn no => is goal (witness (n, "x", q x) (by [#2 n', no, in_inverse n] (q n))))
      val with_one = from some_in (fn nonempty => take_positive "p" nonempty (fn p' => fn p_in => fn p_pos =>
        take_quotient "q" (i', p') p_pos (fn q' => fn _ => fn above =>
          let val no = from (In (#1 q', inv)) (fn q_in => of_inverse (#1 q', q_in) "w" (fn _ => fn w' => fn w_out => fn less_qw =>
                let val less_pw = under (w', p') w_out (by [p_in, #2 p'] (in_or_least (f, r) a (#1 p')))
                    val th = use (Product.keeps_right (q', p', w') less_pw) (use above (through (i', times (q', p'), times (q', w'))))
                in by [th, less_qw] False end))
          in is goal (witness (#1 q', "x", q x) (by [#2 q', no] (q (#1 q')))) end)))
    in by [inside_f', down', up, by [without, with_one] goal] (Cut (f, r) inv) end)

  (* ---- a * (1 / a) = 1 ---- *)
  val one_cut = Below (f, r) i
  fun in_one z = is (Iff (In (z, one_cut), And (Set z, And (In (z, f), less (z, i))))) (N.member (z, one_cut))
  val edge_here = List.foldl (fn (p, th) => fit (find p) th) (values Differences.edge [f, r, s, n, a, Variable "e"]) (difference_premises (f, r, s, n))
  (* a proof from x with (inside a x) and (x + e not in a) *)
  fun take_edge x (e, e_f) e_pos proof =
    let
      val x' = Variable x
      val body = And (in_or_least (f, r) a x', Not (In (Sum.value (x', e), a)))
      val law = chain [cut_a, In (e, f), pos e] (Exists (x, body))
      val th = is law (all_elim e (close ["e"] edge_here))
    in take x (use e_pos (use e_f (use known_a th))) (fn h =>
         proof (x', part h (In (x', f))) (part h (in_or_least (f, r) a x')) (part h (Not (In (Sum.value (x', e), a))))) end
  val product_is_one =
    let
      val nonempty = assume some_in
      val there = fn z_in => Product.out_of (a, inv) (z, z_in) ("x", "y") (fn (x', y') => fn (in_a, in_inv, less_xy) =>
        let
          val z' = Product.in_f (a, inv) (z, z_in)
          val xy = times (x', y')
          val first = from (In (y, inv)) (fn y_in => of_inverse (y, y_in) "w" (fn _ => fn w' => fn w_out => fn less_yw =>
            let val low = Q.replace [Product.turned (w', y')] (Product.keeps_left (x', w', y') (under (w', x') w_out in_a)) (le (#1 xy, #1 (times (y', w'))))
            in less_then_le (z', xy, i') less_xy (Sum.to_le (xy, i') (Sum.le_then_less (xy, times (y', w'), i') low less_yw)) end))
          val second = from (least y) (fn low => by [less_xy, lowest (xy, z') (times_least (x', y') low)] False)
        in by [in_inv, first, second, #2 z', N.element_is_set (#2 z'), in_one z] (In (z, one_cut)) end)
      val back = fn z_in =>
        let
          val z' = (z, by [z_in, in_one z] (In (z, f)))
          val less_z = by [z_in, in_one z] (less (z, i))
          val goal = In (z, Product.both (a, inv))
          val room_here = use less_z (is (Implies (less (z, i), room (f, r, s) (z, i))) (on with_room [z', i']))
        in take_positive "p" nonempty (fn p' => fn p_in => fn p_pos => take "d" room_here (fn h =>
             let
               val d = Variable "d"
               val (d', d_pos) = ((d, part h (In (d, f))), part h (pos d))
               val zd = plus (z', d')
               val below = part h (le (#1 (plus (zd, d')), i))
               val e' = times (p', d')
               val e_pos = positive_product (p', d') p_pos d_pos
             in take_edge "x" e' e_pos (fn x' => fn x_in => fn out =>
                  let
                    val whole = plus (x', e')
                    val p_below = under (whole, p') out (by [p_in, #2 p'] (in_or_least (f, r) a (#1 p')))
                    val whole_pos = outside_positive nonempty whole out
                    val (wz, wd) = (times (whole, z'), times (whole, d'))
                    val e_below = Product.keeps_left (p', whole, d') p_below                              (* e <= whole * d *)
                    val wd_pos = by [e_pos, from (least (#1 wd)) (below_least (e', wd) e_below)] (pos (#1 wd))
                    (* (whole * z + whole * d) + whole * d <= whole * ((z + d) + d) <= whole *)
                    val k = plus (wz, wd)
                    val one = Sum.keeps_left (k, times (whole, zd), wd) (sum_inside (whole, z', d'))
                    val two = sum_inside (whole, zd, d')
                    val three = Q.replace [times_one whole] (Product.keeps_right (whole, plus (zd, d'), i') below) (le (#1 (times (whole, plus (zd, d'))), #1 whole))
                    val th = use two (use one (through (plus (k, wd), plus (times (whole, zd), wd), times (whole, plus (zd, d')))))
                    val th = use three (use th (through (plus (k, wd), times (whole, plus (zd, d')), whole)))
                    val small = less_then_le (k, plus (k, wd), whole) (grow (k, wd) wd_pos) th            (* k < whole = x + e *)
                    val less_x = by [small, from (le (#1 x', #1 wz)) (fn h => Sum.keeps (x', wz, e', wd) h e_below)] (less (#1 wz, #1 x'))
                  in take_between "t" (wz, x') less_x (fn t' => fn less_t => fn t_less =>
                       let
                         val x_pos = greater_positive (t', x') t_less
                         val xw = times (x', whole)
                       in take_quotient "y" (t', xw) (positive_product (x', whole) x_pos whole_pos) (fn y' => fn below => fn above =>
                            let
                              val yw = times (y', whole)
                              val yxw = times (y', xw)
                              (* x * (y * whole) = y * (x * whole), and (x * y) * whole is the same *)
                              val shape = Q.symmetric (associate (x', y', whole))
                              val shape' = Q.transitive (Q.equal [Product.turned (x', y')] (#1 (times (times (x', y'), whole)), #1 (times (times (y', x'), whole))))
                                (associate (y', x', whole))
                              val no_one = from (le (i, #1 yw)) (fn h =>
                                let val th = Q.replace [times_one x'] (Product.keeps_right (x', i', yw) h) (le (#1 x', #1 (times (x', yw))))
                                    val th = Q.replace [Q.transitive shape shape'] th (le (#1 x', #1 yxw))
                                in use below (use th (through (x', yxw, t'))) end)
                              val less_yw = by [no_one, t_less] (less (#1 yw, i))
                              val no_two = from (le (#1 (times (x', y')), z)) (fn h =>
                                let val th = Q.replace [shape', Product.turned (z', whole)] (Product.keeps_left (times (x', y'), z', whole) h) (le (#1 yxw, #1 wz))
                                in use th (use above (through (t', yxw, wz))) end)
                              val less_xy = by [no_two, less_t] (less (z, #1 (times (x', y'))))
                              val y_in = to_inverse nonempty y' whole out less_yw
                            in Product.into (a, inv) z' (#1 x', #1 y') (x_in, by [y_in, #2 y'] (in_or_least (f, r) inv (#1 y')), less_xy) end) end) end) end)) end
      val th = from some_in (fn _ => Sum.same (Product.both (a, inv), one_cut) there back)
      val empty = from (Not some_in) (fn no => Q.from_elements (generalisation "z" (by [is (Iff (In (z, EmptyClass), And (Set z, False))) (N.member (z, EmptyClass)),
        from (In (z, a)) (fn z_in => witness (z, "some.u", In (Variable "some.u", a)) z_in), no] (Iff (In (z, a), In (z, EmptyClass))))))
      val goal = Equal (Product.both (a, inv), one_cut)
    in given [cut_a, Not (Equal (a, EmptyClass))] (by [th, empty, assume (Not (Equal (a, EmptyClass)))] goal) end

  fun none z = is (Iff (In (z, EmptyClass), And (Set z, False))) (N.member (z, EmptyClass))
  val inverse_of_empty =
    let
      val class = Inverse (f, r, m, i) EmptyClass
      val some_here = Exists ("some.u", In (Variable "some.u", EmptyClass))
      fun out w = And (In (w, f), And (Not (In (w, EmptyClass)), less (Product.value (z, w), i)))
      val member = is (Iff (In (z, class), And (Set z, And (In (z, f), And (some_here, Exists ("some.w", out (Variable "some.w"))))))) (N.member (z, class))
      val no = from some_here (fn h => take "u" h (fn h => by [h, none u] False))
    in Q.from_elements (generalisation "z" (by [member, no, none z] (Iff (In (z, class), In (z, EmptyClass))))) end
  val one_not_empty =
    let
      val less_i = by [one_pos, from (le (i, n)) (fn h => below_least (i', n') h n_least)] (less (n, i))
      val n_in = by [less_i, #2 n', N.element_is_set (#2 n'), in_one n] (In (n, one_cut))
      val no = from (Equal (one_cut, EmptyClass)) (fn e => by [Q.replace [e] n_in (In (n, EmptyClass)), none n] False)
    in by [no] (Not (Equal (one_cut, EmptyClass))) end

  val reciprocals = ListPair.mapEq (fn (p, th) => close reciprocal_names (given all (is p th)))
    (reciprocal_laws, [inverse_is_cut, inverse_of_empty, product_is_one, one_not_empty])
end;
