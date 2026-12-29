(* theory_chain/SetTheory/cuts.ML: classes that are closed downwards in an ordered class, and their least upper bounds, proved in
   Stage04. Load after relations.ML. Untrusted: each step is made by S.

   f is a class and r a class of pairs; (x is at most y) means ((x, y) in r). With the fractions for f, the cuts are the real
   numbers. A cut need not be a set: that needs more axioms. So the least upper bound is proved for families of cuts: a class of
   pairs h and a class of indices k give for each i in k the class {x | (i, x) in h}. *)
structure CutNames =
struct
  local
    open Terms Names Symbols
    val v = Variable
    val [a, h, i, k, x, y, z] = List.map v ["cut.a", "cut.h", "cut.i", "cut.k", "cut.x", "cut.y", "cut.z"]
    fun all (Variable x, p) = Forall (x, p) | all _ = raise Fail "all"
    fun some (Variable x, p) = Exists (x, p) | some _ = raise Fail "some"
    fun class (Variable x, p) = Class (x, p) | class _ = raise Fail "class"
    val section = symbol "section" ["cut.h", "cut.i"] (class (x, In (Ordered (i, x), h)))
    val union = symbol "union" ["cut.k", "cut.h"] (class (x, some (i, And (In (i, k), In (Ordered (i, x), h)))))
    val below = symbol "below" ["cut.a", "cut.h", "cut.y"] (class (x, And (In (x, a), Not (In (Ordered (y, x), h)))))
  in
    fun Section (h, i) = section [h, i]                                                   (* {x | (i, x) in h} *)
    fun Union (k, h) = union [k, h]                                                       (* {x | (i, x) in h for some i in k} *)
    fun Below (f, r) y = below [f, r, y]                                                  (* the x in f that are less than y *)
    fun le r (s, t) = In (Ordered (s, t), r)
    fun less r (s, t) = Not (le r (t, s))
    fun Inside (s, t) = all (x, Implies (In (x, s), In (x, t)))
    fun every_in f xs p = List.foldr (fn (x, p) => all (x, Implies (In (x, f), p))) p xs
    (* the laws of the order that are used: two elements can be compared, transitive, and between two there is another one *)
    fun compared (f, r) = every_in f [x, y] (Or (le r (x, y), le r (y, x)))
    fun transitive (f, r) = every_in f [x, y, z] (Implies (le r (x, y), Implies (le r (y, z), le r (x, z))))
    fun between (f, r) (x, y) = some (z, And (In (z, f), And (less r (x, z), less r (z, y))))
    fun dense (f, r) = every_in f [x, y] (Implies (less r (x, y), between (f, r) (x, y)))
    (* a is a cut: it has only elements of f, with y also each x that is at most y, no greatest element, and not all elements of f *)
    fun closed_down (f, r) a = every_in f [x] (every_in a [y] (Implies (le r (x, y), In (x, a))))
    fun greater r a x = some (y, And (In (y, a), less r (x, y)))
    fun no_greatest r a = every_in a [x] (greater r a x)
    fun not_all f a = some (x, And (In (x, f), Not (In (x, a))))
    fun Cut (f, r) a = And (Inside (a, f), And (closed_down (f, r) a, And (no_greatest r a, not_all f a)))
    (* p for each class {x | (i, x) in h} with i in k *)
    fun each (k, h) p = every_in k [i] (p (Section (h, i)))
    (* the theorems, for all f, r, a, b, h, k, x, y *)
    val names = ["f", "r", "a", "b", "h", "k", "x", "y"]
    val cut_laws =
      let
        val (f, r, a, b, h, k, x, y) = (v "f", v "r", v "a", v "b", v "h", v "k", v "x", v "y")
        fun chain ps q = List.foldr Implies q ps
        val order = [compared (f, r), transitive (f, r)]
      in
        [(* a family of cuts that are inside a cut b: the union is a cut *)
         chain [each (k, h) (Cut (f, r)), Cut (f, r) b, each (k, h) (fn c => Inside (c, b))] (Cut (f, r) (Union (k, h))),
         (* the union is an upper bound of the family, and the least one *)
         each (k, h) (fn c => Inside (c, Union (k, h))),
         Implies (each (k, h) (fn c => Inside (c, b)), Inside (Union (k, h), b)),
         (* two cuts can be compared *)
         chain [compared (f, r), Cut (f, r) a, Cut (f, r) b] (Or (Inside (a, b), Inside (b, a))),
         (* each element y of f has a cut, and these cuts are ordered as the elements *)
         chain (order @ [dense (f, r), In (y, f)]) (Cut (f, r) (Below (f, r) y)),
         chain (order @ [In (x, f), In (y, f)]) (Iff (le r (x, y), Inside (Below (f, r) x, Below (f, r) y)))]
      end
  end
end;

functor Cuts (structure Before : STAGE03 structure S : STAGE04 where type stage03 = Before.theorem
              val definitions : Kernel.theorem list) :
sig
  val cuts : S.theorem list                                (* every names p for each p of cut_laws *)
end =
struct
  structure Tools = Tools (structure Before = Before structure S = S val definitions = definitions)
  open Terms S Tools.Rules Tools Names CutNames
  val [f, r, a, b, h, k, i, x, y, z] = List.map Variable ["f", "r", "a", "b", "h", "k", "i", "x", "y", "z"]
  fun is p th = Q.replace [] th p
  fun from p proof = discharge p (proof (assume p))
  (* p for all x, from the proof of the part after "all x" *)
  fun every_x (x, p) th = is p (generalisation x th)
  val set = N.element_is_set
  fun part th p = by [th] p
  (* th: (all x (x in c -> p)); here for t, from (t in c) *)
  fun apply th t inside = use inside (all_elim t th)

  (* k, h, i, x: ((i in k) -> ((x in section i) -> (x in the union))) *)
  val in_section = is (Iff (In (x, Section (h, i)), And (Set x, le h (i, x)))) (N.member (x, Section (h, i)))
  val one_of = Exists ("i", And (In (i, k), le h (i, x)))
  val in_union = is (Iff (In (x, Union (k, h)), And (Set x, one_of))) (N.member (x, Union (k, h)))
  val into_union = close ["i", "x"] (from (In (i, k)) (fn i_in => from (In (x, Section (h, i))) (fn x_in =>
    by [in_union, in_section, x_in, witness (i, "i", And (In (i, k), le h (i, x))) (by [i_in, in_section, x_in] (And (In (i, k), le h (i, x))))]
      (In (x, Union (k, h))))))
  (* from (t in the union): a proof of p from (i in k) and (t in section i) *)
  val from_union = close ["x"] (from (In (x, Union (k, h))) (fn x_in =>
    let val q = And (In (i, k), In (x, Section (h, i)))
    in take "i" (by [in_union, x_in] one_of) (fn i_in => witness (i, "i", q) (by [i_in, in_section, in_union, x_in] q)) end))
  fun out_of_union (t, th) proof =
    take "i" (use th (all_elim t from_union)) (fn one => proof (by [one] (In (i, k))) (by [one] (In (t, Section (h, i)))))
  fun to_union t i_in t_in = use t_in (use i_in (values into_union [i, t]))

  val c = Section (h, i)
  val u = Union (k, h)
  val union_is_cut =
    let
      val [cuts, bound, inside_b] = [each (k, h) (Cut (f, r)), Cut (f, r) b, each (k, h) (fn c => Inside (c, b))]
      fun cut i_in = is (Cut (f, r) c) (apply (assume cuts) i i_in)
      val inside = every_x ("x", Inside (u, f)) (from (In (x, u)) (fn x_in => out_of_union (x, x_in) (fn i_in => fn x_in =>
        apply (part (cut i_in) (Inside (c, f))) x x_in)))
      val down = is (closed_down (f, r) u) (close ["x"] (from (In (x, f)) (fn x_in => close ["y"] (from (In (y, u)) (fn y_in =>
        from (le r (x, y)) (fn less => out_of_union (y, y_in) (fn i_in => fn y_in =>
          to_union x i_in (use less (apply (apply (part (cut i_in) (closed_down (f, r) c)) x x_in) y y_in)))))))))
      val up = is (no_greatest r u) (close ["x"] (from (In (x, u)) (fn x_in => out_of_union (x, x_in) (fn i_in => fn x_in =>
        take "y" (is (greater r c x) (apply (part (cut i_in) (no_greatest r c)) x x_in)) (fn y_in =>
          let val q = And (In (y, u), less r (x, y))
          in is (greater r u x) (witness (y, "y", q) (by [y_in, to_union y i_in (part y_in (In (y, c)))] q)) end)))))
      val proper = take "x" (part (assume bound) (not_all f b)) (fn out =>
        let
          val no = from (In (x, u)) (fn x_in => out_of_union (x, x_in) (fn i_in => fn x_in =>
            apply (is (Inside (c, b)) (apply (assume inside_b) i i_in)) x x_in))
          val q = And (In (x, f), Not (In (x, u)))
        in is (not_all f u) (witness (x, "x", q) (by [out, no] q)) end)
    in given [cuts, bound, inside_b] (by [inside, down, up, proper] (Cut (f, r) u)) end
  val upper_bound = is (each (k, h) (fn c => Inside (c, u)))
    (close ["i"] (from (In (i, k)) (fn i_in => close ["x"] (from (In (x, c)) (fn x_in => to_union x i_in x_in)))))
  val least = from (each (k, h) (fn c => Inside (c, b))) (fn inside_b =>
    every_x ("x", Inside (u, b)) (from (In (x, u)) (fn x_in => out_of_union (x, x_in) (fn i_in => fn x_in =>
      apply (is (Inside (c, b)) (apply inside_b i i_in)) x x_in))))

  (* (x is at most y) or the reverse, for elements of f *)
  fun compare (x_in, y_in) (x, y) = is (Or (le r (x, y), le r (y, x))) (apply (apply (assume (compared (f, r))) x x_in) y y_in)
  fun through (x_in, y_in, z_in) (x, y, z) =
    is (Implies (le r (x, y), Implies (le r (y, z), le r (x, z)))) (apply (apply (apply (assume (transitive (f, r))) x x_in) y y_in) z z_in)
  val comparable =
    let
      val (cut_a, cut_b) = (Cut (f, r) a, Cut (f, r) b)
      (* if x is in a and not in b, then b is inside a *)
      val other = given [In (x, a), Not (In (x, b))] (every_x ("y", Inside (b, a)) (from (In (y, b)) (fn y_in =>
        let
          fun inside (s, cut, t) t_in = apply (part (assume cut) (Inside (s, f))) t t_in
          fun down (s, cut) (t, t_in) (t', t'_in) = is (Implies (le r (t, t'), In (t, s)))
            (apply (apply (part (assume cut) (closed_down (f, r) s)) t t_in) t' t'_in)
          val x_in = assume (In (x, a))
          val (x_f, y_f) = (inside (a, cut_a, x) x_in, inside (b, cut_b, y) y_in)
        in by [assume (Not (In (x, b))), compare (x_f, y_f) (x, y), down (b, cut_b) (x, x_f) (y, y_in), down (a, cut_a) (y, y_f) (x, x_in)]
             (In (y, a)) end)))
      val no = Not (Inside (b, a))
      val turned = from no (fn no => every_x ("x", Inside (a, b)) (by [no, other] (Implies (In (x, a), In (x, b)))))
    in given [compared (f, r), cut_a, cut_b] (by [turned] (Or (Inside (a, b), Inside (b, a)))) end

  (* ---- the cut of an element ---- *)
  fun low y = Below (f, r) y
  fun in_low (x, y) = is (Iff (In (x, low y), And (Set x, And (In (x, f), less r (x, y))))) (N.member (x, low y))
  val (x_f, y_f, z_f) = (assume (In (x, f)), assume (In (y, f)), assume (In (z, f)))
  val low_is_cut =
    let
      val inside = every_x ("x", Inside (low y, f)) (by [in_low (x, y)] (Implies (In (x, low y), In (x, f))))
      val down = is (closed_down (f, r) (low y)) (close ["x"] (from (In (x, f)) (fn x_f => close ["z"] (from (In (z, low y)) (fn z_in =>
        let val z_f = by [z_in, in_low (z, y)] (In (z, f))
        in by [z_in, in_low (z, y), in_low (x, y), set x_f, x_f, through (y_f, x_f, z_f) (y, x, z)] (Implies (le r (x, z), In (x, low y))) end)))))
      val up = is (no_greatest r (low y)) (close ["x"] (from (In (x, low y)) (fn x_in =>
        let val x_f = by [x_in, in_low (x, y)] (In (x, f))
            val less_y = by [x_in, in_low (x, y)] (less r (x, y))
            val some = use less_y (is (Implies (less r (x, y), between (f, r) (x, y))) (apply (apply (assume (dense (f, r))) x x_f) y y_f))
            val q = And (In (z, low y), less r (x, z))
        in take "z" some (fn one => is (greater r (low y) x) (witness (z, "z", q)
             (by [one, set (by [one] (In (z, f))), in_low (z, y)] q))) end)))
      val proper =
        let fun q x = And (In (x, f), Not (In (x, low y)))
        in is (not_all f (low y)) (witness (y, "x", q x) (by [y_f, in_low (y, y), compare (y_f, y_f) (y, y)] (q y))) end
    in given [compared (f, r), transitive (f, r), dense (f, r), In (y, f)] (by [inside, down, up, proper] (Cut (f, r) (low y))) end
  val same_order =
    let
      val inside = Inside (low x, low y)
      val there = from (le r (x, y)) (fn less => every_x ("z", inside) (from (In (z, low x)) (fn z_in =>
        let val z_f = by [z_in, in_low (z, x)] (In (z, f))
        in by [z_in, in_low (z, x), in_low (z, y), less, through (x_f, y_f, z_f) (x, y, z)] (In (z, low y)) end)))
      val back = from inside (fn inside => by [all_elim y inside, in_low (y, x), in_low (y, y), set y_f, y_f, compare (y_f, y_f) (y, y)] (le r (x, y)))
    in given [compared (f, r), transitive (f, r), In (x, f), In (y, f)] (by [there, back] (Iff (le r (x, y), inside))) end

  val cuts = ListPair.mapEq (fn (p, th) => close names (is p th))
    (cut_laws, [union_is_cut, upper_bound, least, comparable, low_is_cut, same_order])
end;
