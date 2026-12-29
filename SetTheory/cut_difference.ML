(* theory_chain/SetTheory/cut_difference.ML: subtraction of cuts, proved in Stage04. Load after cut_operations.ML. Untrusted: each
   step is made by S.

   f, r and o are as in cut_operations.ML, with o as addition, and n is the element 0 of f. b - a has the elements z with z + w in
   b for some w that is not in a. If a is inside b, then a + (b - a) = b, and if b is inside a, then b - a is empty. *)
structure CutDifferenceNames =
struct
  local
    open Terms Names ArithmeticNames CutNames CutOperationNames Symbols
    val v = Variable
    val [a, b, c, f, r, x, y, z, w, op'] =
      List.map v ["op.a", "op.b", "op.c", "op.f", "op.r", "op.x", "op.y", "op.z", "op.v", "op.o"]
    fun some (Variable x, p) = Exists (x, p) | some _ = raise Fail "some"
    val difference = symbol "difference" ["op.f", "op.r", "op.o", "op.b", "op.a"]
      (Class ("op.z", And (In (z, f), some (w, And (In (w, f), And (Not (In (w, a)), In (At op' (z, w), b)))))))
    fun chain ps q = List.foldr Implies q ps
  in
    fun Difference (f, r, o') (b, a) = difference [f, r, o', b, a]                         (* b - a *)
    fun positive (f, r) x = Not (least (f, r) x)
    (* the laws that are used besides operation_laws: x < x + y for positive y; if x < y, then (x + z) + z is at most y for some
       positive z; if x is at most y, then y has the same value as x + z for some z *)
    fun grows (f, r, o') = every_in f [x, y] (Implies (positive (f, r) y, less r (x, At o' (x, y))))
    fun room (f, r, o') (x, y) = some (z, And (In (z, f), And (positive (f, r) z, le r (At o' (At o' (x, z), z), y))))
    fun has_room (f, r, o') = every_in f [x, y] (Implies (less r (x, y), room (f, r, o') (x, y)))
    fun rest (f, r, o') (x, y) = some (z, And (In (z, f), And (le r (At o' (x, z), y), le r (y, At o' (x, z)))))
    fun subtracts (f, r, o') = every_in f [x, y] (Implies (le r (x, y), rest (f, r, o') (x, y)))
    (* the multiples of a positive x pass each y: a class c that is closed downwards, has the element n, and with z also z + x, has
       each element y of f *)
    fun multiples (f, r, o', n) (x, y) = Forall ("op.c", chain [closed_down (f, r) c, In (n, c),
      every_in f [z] (Implies (In (z, c), In (At o' (z, x), c)))] (In (y, c)))
    fun archimedean (f, r, o', n) = every_in f [x, y] (Implies (positive (f, r) x, multiples (f, r, o', n) (x, y)))
    fun difference_premises (f, r, o', n) = operation_laws (f, r, o') @
      [neutral (f, r, o') n, least (f, r) n, grows (f, r, o'), has_room (f, r, o'), subtracts (f, r, o'), archimedean (f, r, o', n)]

    (* for a cut c and a positive e: there is x, in c or least, so that x + e is not in c *)
    val edge_names = ["f", "r", "o", "n", "c", "e"]
    val edge_law =
      let val [f, r, o', n, c, e] = List.map v edge_names
      in chain (difference_premises (f, r, o', n)) (chain [Cut (f, r) c, In (e, f), positive (f, r) e]
           (some (x, And (in_or_least (f, r) c x, Not (In (At o' (x, e), c)))))) end

    (* the theorems, for all f, r, o, n, a, b, c, from difference_premises (f, r, o, n) *)
    val difference_names = ["f", "r", "o", "n", "a", "b", "c"]
    val difference_laws =
      let
        val [f, r, o', n, a, b, c] = List.map v difference_names
        val (cut, plus, minus) = (Cut (f, r), Combined (f, r, o'), Difference (f, r, o'))
      in
        [chain [cut a, cut b] (cut (minus (b, a))),
         chain [cut a, cut b, Inside (a, b)] (Equal (plus (a, minus (b, a)), b)),
         chain [cut a, cut b, Inside (b, a)] (Equal (minus (b, a), EmptyClass)),
         chain [cut a, cut b, cut c, Inside (plus (a, c), plus (b, c))] (Inside (a, b)),
         chain [cut a, cut b, cut c, Equal (plus (a, c), plus (b, c))] (Equal (a, b))]
      end
  end
end;

functor CutDifferences (structure Before : STAGE03 structure S : STAGE04 where type stage03 = Before.theorem
                        val definitions : Kernel.theorem list) :
sig
  (* every difference_names (chain (difference_premises (f, r, o, n)) p) for each p of difference_laws *)
  val differences : S.theorem list
  val edge : S.theorem                                     (* every edge_names edge_law *)
end =
struct
  structure R = CutOperationRules (structure Before = Before structure S = S val definitions = definitions val name = "o")
  open R Terms S R.Tools.Rules R.Tools Names ArithmeticNames CutNames CutOperationNames CutDifferenceNames
  val (le, less, least) = (R.le, R.less, R.least)          (* for f and r *)
  val [n, e, t, v] = List.map Variable ["n", "e", "t", "v"]
  val system = (f, r, o')
  val all = difference_premises (f, r, o', n)
  val [is_neutral, n_least, growing, with_room, subtracting, passing] = List.map assume (List.drop (all, 8))
  fun part_of h p = by [h] p
  val n' = (n, part_of is_neutral (In (n, f)))
  fun pos x = positive (f, r) x
  (* elements are pairs (term, the theorem that it is in f), as in CutOperationRules *)
  fun itself x = by [compare (x, x)] (le (term x, term x))
  fun grow (x, y) y_pos = use y_pos (is (Implies (pos (term y), less (term x, value (term x, term y)))) (on growing [x, y]))
  (* x + n = x *)
  fun alone x = is (Equal (value (term x, n), term x))
    (on (part_of is_neutral (every_in f [Variable "op.y"] (Equal (value (Variable "op.y", n), Variable "op.y")))) [x])
  fun at_least x = lowest (n', x) n_least                                                (* n <= x *)
  (* x <= x + y *)
  fun adds (x, y) = Q.replace [alone x] (keeps_right (x, n', y) (at_least y)) (le (term x, value (term x, term y)))
  fun swap (x, y) = turned (x, y)
  (* (x + y) + z = (x + z) + y *)
  fun exchange (x, y, z) =
    let fun assoc (x, y, z) = is (Equal (value (value (term x, term y), term z), value (term x, value (term y, term z)))) (on associating [x, y, z])
    in Q.transitive (assoc (x, y, z)) (Q.transitive
         (Q.equal [swap (y, z)] (value (term x, value (term y, term z)), value (term x, value (term z, term y)))) (Q.symmetric (assoc (x, z, y)))) end
  (* from (x < y): a proof from a positive z with (x + z) + z <= y *)
  fun take_room z (x, y) th proof =
    take z (use th (is (Implies (less (term x, term y), room system (term x, term y))) (on with_room [x, y]))) (fn h =>
      let val z' = Variable z
      in proof (z', part_of h (In (z', f))) (part_of h (pos z')) (part_of h (le (value (value (term x, z'), z'), term y))) end)
  fun element cut (a, x) x_in = (x, use x_in (inside_f (a, cut) x))
  (* from (x in a) and the theorem that a is a cut: a proof from a greater y in a *)
  fun greater_one cut a y (x, x_in) proof =
    take y (is (greater r a x) (on (part_of cut (no_greatest r a)) [(x, x_in)])) (fn h =>
      let val y_in = part_of h (In (Variable y, a))
      in proof (element cut (a, Variable y) y_in) y_in (part_of h (less (x, Variable y))) end)
  (* from (y in a) and x <= y: (x in a). From (x not in a) and (y in a): y <= x *)
  fun lower cut a (x, y) y_in th = use th (down (a, cut) (x, term y) y_in)
  fun under cut a (x, y) x_out y_in = by [x_out, down (a, cut) (x, term y) y_in, compare (x, y)] (le (term y, term x))
  (* y <= x, from (inside a y) and (x not in a) *)
  fun inside_under cut a (x, y) x_out y_in =
    by [y_in, from (In (term y, a)) (fn th => under cut a (x, y) x_out th), from (least (term y)) (lowest (y, x))] (le (term y, term x))

  (* ---- the edge of a cut: for a positive e there is x in c, or x is least, so that x + e is not in c ---- *)
  fun edge_body x = And (inside c x, Not (In (value (x, e), c)))
  val edge =
    let
      val (cut, e', e_pos) = (assume (Cut (f, r) c), (e, assume (In (e, f))), assume (pos e))
      val some_edge = Exists ("x", edge_body x)
      val none = Not some_edge
      val d = Class ("some.v", inside c (Variable "some.v"))
      fun in_d t = is (Iff (In (t, d), And (Set t, inside c t))) (N.member (t, d))
      val th = take "u" (part_of cut (not_all f c)) (fn out =>
        let
          val u' = (u, part_of out (In (u, f)))
          val top = product (u', e')
          val d_down = is (closed_down (f, r) d) (close ["x"] (from (In (x, f)) (fn x_f => close ["y"] (from (In (y, d)) (fn y_in =>
            from (le (x, y)) (fn less_y =>
              let
                val y_f = by [y_in, in_d y] (In (y, f))
                val one = from (In (y, c)) (fn th => lower cut c ((x, x_f), (y, y_f)) th less_y)
                val two = from (least y) (fn low => is (least x) (close ["w"] (from (In (w, f)) (fn w_f =>
                  use (lowest ((y, y_f), (w, w_f)) low) (use less_y (through ((x, x_f), (y, y_f), (w, w_f))))))))
              in by [y_in, in_d y, in_d x, set x_f, x_f, one, two] (In (x, d)) end))))))
          val start = by [in_d n, set (#2 n'), #2 n', n_least] (In (n, d))
          val step = is (every_in f [Variable "op.z"] (Implies (In (Variable "op.z", d), In (value (Variable "op.z", e), d))))
            (close ["x"] (from (In (x, f)) (fn x_f => from (In (x, d)) (fn x_in =>
              let
                val xe = product ((x, x_f), e')
                val back = from (Not (In (value (x, e), c))) (fn no =>
                  is some_edge (witness (x, "x", edge_body x) (by [no, x_in, in_d x] (edge_body x))))
              in by [assume none, back, in_d (term xe), set (#2 xe), #2 xe] (In (term xe, d)) end))))
          val law = use e_pos (is (Implies (pos e, multiples (f, r, o', n) (e, term top))) (on passing [e', top]))
          val top_in = use step (use start (use d_down (is (chain [closed_down (f, r) d, In (n, d),
            every_in f [Variable "op.z"] (Implies (In (Variable "op.z", d), In (value (Variable "op.z", e), d)))] (In (term top, d))) (all_elim d law))))
          val high = grow (u', e') e_pos
          val not_in = from (In (term top, c)) (fn th => lower cut c (u', top) th (to_le (u', top) high))
        in by [top_in, in_d (term top), out, not_in, high, from (least (term top)) (lowest (top, u'))] False end)
    in close ["c", "e"] (given [Cut (f, r) c, In (e, f), pos e] (by [from none (fn _ => th)] some_edge)) end
  (* a proof from an element x with (inside c x) and (x + e not in c), for a cut c and a positive e *)
  fun take_edge x cut c (e', e_pos) proof =
    let
      val x' = Variable x
      val body = And (inside c x', Not (In (value (x', term e'), c)))
      val th = is (chain [Cut (f, r) c, In (term e', f), pos (term e')] (Exists (x, body))) (values edge [c, term e'])
    in take x (use e_pos (use (#2 e') (use cut th))) (fn h =>
         proof (x', part_of h (In (x', f))) (part_of h (inside c x')) (part_of h (Not (In (value (x', term e'), c))))) end

  (* ---- b - a ---- *)
  fun minus (b, a) = Difference (f, r, o') (b, a)
  val (known_a, known_b, known_c) = (assume cut_a, assume cut_b, assume cut_c)
  fun outside z w = And (In (w, f), And (Not (In (w, a)), In (value (z, w), b)))
  fun some_w z = Exists ("some.w", outside z (Variable "some.w"))
  val ba = minus (b, a)
  fun in_minus z = is (Iff (In (z, ba), And (Set z, And (In (z, f), some_w z)))) (N.member (z, ba))
  (* z in b - a, from w not in a and z + w in b, and a proof from such an element w *)
  fun to_minus (z, z_f) (w, w_f) w_out sum_in =
    by [set z_f, z_f, in_minus z, witness (w, "some.w", outside z (Variable "some.w")) (by [w_f, w_out, sum_in] (outside z w))] (In (z, ba))
  fun of_minus (z, z_in) w proof =
    let val w' = Variable w
    in take w (by [z_in, in_minus z] (some_w z)) (fn h =>
         proof (z, by [z_in, in_minus z] (In (z, f))) (w', part_of h (In (w', f))) (part_of h (Not (In (w', a)))) (part_of h (In (value (z, w'), b)))) end

  val minus_is_cut =
    let
      val inside_f' = every_x ("z", Inside (ba, f)) (by [in_minus z] (Implies (In (z, ba), In (z, f))))
      val down' = is (closed_down (f, r) ba) (close ["x"] (from (In (x, f)) (fn x_f => close ["z"] (from (In (z, ba)) (fn z_in =>
        from (le (x, z)) (fn less_z => of_minus (z, z_in) "w" (fn z' => fn w' => fn w_out => fn sum_in =>
          to_minus (x, x_f) w' w_out (lower known_b b (product ((x, x_f), w'), product (z', w')) sum_in (keeps_left ((x, x_f), z', w') less_z))))))))) 
      val up = is (no_greatest r ba) (close ["z"] (from (In (z, ba)) (fn z_in => of_minus (z, z_in) "w" (fn z' => fn w' => fn w_out => fn sum_in =>
        let val zw = product (z', w')
        in greater_one known_b b "t" (term zw, sum_in) (fn t' => fn t_in => fn less_t =>
             take_room "e" (zw, t') less_t (fn e' => fn e_pos => fn below_t =>
               let
                 (* z + e is greater and in b - a: (z + e) + w = (z + w) + e <= ((z + w) + e) + e <= t *)
                 val ze = product (z', e')
                 val zwe = product (zw, e')
                 val low = use below_t (use (adds (zwe, e')) (through (zwe, product (zwe, e'), t')))
                 val low = Q.replace [exchange (z', w', e')] low (le (value (term ze, w), t))
                 val there = to_minus ze w' w_out (lower known_b b (product (ze, w'), t') t_in low)
                 fun q x = And (In (x, ba), less (z, x))
               in is (greater r ba z) (witness (term ze, "x", q x) (by [there, grow (z', e') e_pos] (q (term ze)))) end)) end))))
      val proper = take "u" (part_of known_b (not_all f b)) (fn out =>
        let
          val u' = (u, part_of out (In (u, f)))
          val no = from (In (u, ba)) (fn u_in => of_minus (u, u_in) "w" (fn _ => fn w' => fn _ => fn sum_in =>
            by [out, lower known_b b (u', product (u', w')) sum_in (adds (u', w'))] False))
          fun q x = And (In (x, f), Not (In (x, ba)))
        in is (not_all f ba) (witness (u, "x", q x) (by [out, no] (q u))) end)
    in given [cut_a, cut_b] (by [inside_f', down', up, proper] (Cut (f, r) ba)) end

  val sum_is_whole =
    let
      val a_in_b = assume (Inside (a, b))
      fun in_b t t_in = use t_in (is (Implies (In (t, a), In (t, b))) (all_elim t (is (Forall ("x", Implies (In (x, a), In (x, b)))) a_in_b)))
      val there = fn z_in => out_of (a, ba) (z, z_in) ("x", "y") (fn (x', y') => fn (in_a, in_ba, less_xy) =>
        let
          val z' = in_f (a, ba) (z, z_in)
          val xy = product (x', y')
          val goal = In (z, b)
          (* y in b - a: x <= w, so z < x + y <= y + w *)
          val first = from (In (y, ba)) (fn y_in => of_minus (y, y_in) "w" (fn _ => fn w' => fn w_out => fn sum_in =>
            let val less_z = less_then_le (z', xy, product (w', y')) less_xy (keeps_left (x', w', y') (inside_under known_a a (w', x') w_out in_a))
                val less_z = Q.replace [swap (w', y')] less_z (less (z, value (y, w)))
            in lower known_b b (z', product (y', w')) sum_in (to_le (z', product (y', w')) less_z) end))
          (* y is a least element: z < x + y <= x *)
          val second = from (least y) (fn low =>
            let
              val low = Q.replace [alone x'] (keeps_right (x', y', n') (lowest (y', n') low)) (le (value (x, y), x))
              val less_z = less_then_le (z', xy, x') less_xy low
            in by [in_a, from (In (x, a)) (fn x_in => lower known_b b (z', x') (in_b x x_in) (to_le (z', x') less_z)),
                   from (least x) (fn low => lowest (x', z') low), less_z] goal end)
        in by [in_ba, first, second] goal end)
      val back = fn z_in =>
        let
          val z' = element known_b (b, z) z_in
          val goal = In (z, both (a, ba))
          val first = from (In (z, a)) (fn z_a => greater_one known_a a "x" (z, z_a) (fn x' => fn x_in => fn less_x =>
            into (a, ba) z' (x, n) (by [x_in, #2 x'] (inside a x), by [n_least, #2 n'] (inside ba n), Q.replace [alone x'] less_x (less (z, value (x, n))))))
          (* z is not in a: with (z + e) + e <= t in b, x + e not in a and x + q = z: q + e is in b - a, and z < x + (q + e) *)
          val second = from (Not (In (z, a))) (fn z_out => greater_one known_b b "t" (z, z_in) (fn t' => fn t_in => fn less_t =>
            take_room "e" (z', t') less_t (fn e' => fn e_pos => fn below_t => take_edge "x" known_a a (e', e_pos) (fn x' => fn x_a => fn out =>
              take "q" (use (inside_under known_a a (z', x') z_out x_a) (is (Implies (le (x, z), rest system (x, z))) (on subtracting [x', z']))) (fn h =>
                let
                  val q = Variable "q"
                  val q' = (q, part_of h (In (q, f)))
                  val (below, above) = (part_of h (le (value (x, q), z)), part_of h (le (z, value (x, q))))
                  val (xq, xe, qe) = (product (x', q'), product (x', e'), product (q', e'))
                  val assoc = is (Equal (value (value (x, q), e), value (x, value (q, e)))) (on associating [x', q', e'])
                  val less_z = less_then_le (z', product (z', e'), product (xq, e')) (grow (z', e') e_pos) (keeps_left (z', xq, e') above)
                  val less_z = Q.replace [assoc] less_z (less (z, value (x, value (q, e))))
                  (* (q + e) + (x + e) = ((x + q) + e) + e <= (z + e) + e *)
                  val low = keeps_left (product (xq, e'), product (z', e'), e') (keeps_left (xq, z', e') below)
                  val low = use below_t (use low (through (product (product (xq, e'), e'), product (product (z', e'), e'), t')))
                  val shape = Q.transitive (Q.equal [exchange (x', q', e')] (value (value (value (x, q), e), e), value (value (value (x, e), q), e)))
                    (Q.transitive (is (Equal (value (value (value (x, e), q), e), value (value (x, e), value (q, e)))) (on associating [xe, q', e'])) (swap (xe, qe)))
                  val low = Q.replace [shape] low (le (value (term qe, term xe), t))
                  val there = to_minus qe xe out (lower known_b b (product (qe, xe), t') t_in low)
                in into (a, ba) z' (x, term qe) (x_a, by [there, #2 qe] (inside ba (term qe)), less_z) end)))))
        in by [first, second] goal end
    in given [cut_a, cut_b, Inside (a, b)] (same (both (a, ba), b) there back) end

  val nothing_left = given [cut_a, cut_b, Inside (b, a)] (Q.from_elements (generalisation "z"
    (let val no = from (In (z, ba)) (fn z_in => of_minus (z, z_in) "w" (fn z' => fn w' => fn w_out => fn sum_in =>
           let val zw = product (z', w')
               val w_b = lower known_b b (w', product (w', z')) (Q.replace [swap (z', w')] sum_in (In (value (w, z), b))) (adds (w', z'))
               val w_a = use w_b (is (Implies (In (w, b), In (w, a))) (all_elim w (is (Forall ("x", Implies (In (x, b), In (x, a)))) (assume (Inside (b, a))))))
           in by [w_a, w_out] False end))
     in by [no, is (Iff (In (z, EmptyClass), And (Set z, False))) (N.member (z, EmptyClass))] (Iff (In (z, ba), In (z, EmptyClass))) end)))

  val cancel_inside =
    let
      val whole = assume (Inside (both (a, c), both (b, c)))
      val th = every_x ("x", Inside (a, b)) (from (In (x, a)) (fn x_in => greater_one known_a a "y" (x, x_in) (fn y' => fn y_in => fn less_y =>
        let val x' = element known_a (a, x) x_in
        in take_room "e" (x', y') less_y (fn e' => fn e_pos => fn below_y => take_edge "w" known_c c (e', e_pos) (fn w' => fn w_c => fn out =>
             let
               (* (x + e) + w < ((x + e) + w) + e = ((x + e) + e) + w <= y + w *)
               val xe = product (x', e')
               val s' = product (xe, w')
               val less_s = Q.replace [exchange (xe, w', e')] (grow (s', e') e_pos) (less (term s', value (value (term xe, e), w)))
               val less_s = less_then_le (s', product (product (xe, e'), w'), product (y', w')) less_s (keeps_left (product (xe, e'), y', w') below_y)
               val s_in = into (a, c) s' (y, w) (by [y_in, #2 y'] (inside a y), w_c, less_s)
               val s_in = use s_in (is (Implies (In (term s', both (a, c)), In (term s', both (b, c)))) (all_elim (term s')
                 (is (Forall ("z", Implies (In (z, both (a, c)), In (z, both (b, c))))) whole)))
             in out_of (b, c) (term s', s_in) ("u", "v") (fn (u', v') => fn (in_b, in_c, less_uv) =>
                  let
                    (* v <= w + e, so x + (e + w) < u + (w + e), and so x < u *)
                    val we = product (w', e')
                    val less_uv = less_then_le (s', product (u', v'), product (u', we)) less_uv (keeps_right (u', v', we) (inside_under known_c c (we, v') out in_c))
                    val shape = Q.transitive (exchange (x', e', w')) (is (Equal (value (value (x, w), e), value (x, value (w, e)))) (on associating [x', w', e']))
                    val less_uv = Q.replace [shape] less_uv (less (value (x, term we), value (u, term we)))
                    val less_u = by [less_uv, from (le (u, x)) (fn th => keeps_left (u', x', we) th)] (less (x, u))
                  in by [in_b, less_u, from (In (u, b)) (fn th => lower known_b b (x', u') th (to_le (x', u') less_u)), from (least u) (lowest (u', x'))]
                       (In (x, b)) end) end)) end)))
    in given [cut_a, cut_b, cut_c, Inside (both (a, c), both (b, c))] th end
  val cancel_equal =
    let
      val law = close ["a", "b", "c"] cancel_inside
      val e = assume (Equal (both (a, c), both (b, c)))
      fun inside_from e (s, t) = is (Inside (s, t)) (generalisation "z" (by [Q.equivalent [e] (In (z, s), In (z, t))] (Implies (In (z, s), In (z, t)))))
      val one = use (inside_from e (both (a, c), both (b, c))) (use known_c (use known_b (use known_a (values law [a, b, c]))))
      val two = use (inside_from e (both (b, c), both (a, c))) (use known_c (use known_a (use known_b (values law [b, a, c]))))
      fun at_z (s, t) th = is (Implies (In (z, s), In (z, t))) (all_elim z (is (Forall ("x", Implies (In (x, s), In (x, t)))) th))
    in given [cut_a, cut_b, cut_c, Equal (both (a, c), both (b, c))]
         (Q.from_elements (generalisation "z" (by [at_z (a, b) one, at_z (b, a) two] (Iff (In (z, a), In (z, b)))))) end

  val differences = ListPair.mapEq (fn (p, th) => close difference_names (given all (is p th)))
    (difference_laws, [minus_is_cut, sum_is_whole, nothing_left, cancel_inside, cancel_equal])
  val edge = close edge_names (is edge_law (given all (values edge [c, e])))
end;
