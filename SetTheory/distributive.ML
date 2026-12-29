(* theory_chain/SetTheory/distributive.ML: a * (b + c) = a * b + a * c for real numbers that are not negative, proved in Stage04.
   Load after real_numbers.ML. Untrusted: each step is made by S.

   First for any two operations on an ordered class, s for + and m for *, and their cuts, as in cut_operations.ML. For fractions
   the two sides are different pairs with the same value, so the premise says only that each is at most the other. *)
structure DistributiveNames =
struct
  local
    open Terms ArithmeticNames CutNames FractionNames CutOperationNames RealNames
    val [f, r, s, m, a, b, c] = List.map Variable ["f", "r", "s", "m", "a", "b", "c"]
    fun chain ps q = List.foldr Implies q ps
  in
    val general_names = ["f", "r", "s", "m", "a", "b", "c"]
    fun premises (f, r, s, m) = operation_laws (f, r, s) @ operation_laws (f, r, m) @ [distributes (f, r, s, m)]
    fun equation (sum, product) = Equal (product (a, sum (b, c)), sum (product (a, b), product (a, c)))
    (* this is true for all classes a, b, c, not only for cuts *)
    val general_law = chain (premises (f, r, s, m)) (equation (Combined (f, r, s), Combined (f, r, m)))
    val real_law = List.foldr Forall (equation (RealSum, RealProduct)) ["a", "b", "c"]
  end
end;

functor DistributiveCuts (structure Before : STAGE03 structure S : STAGE04 where type stage03 = Before.theorem
                          val definitions : Kernel.theorem list) =
struct
  (* the steps for the operation s, and for m *)
  structure Sum = CutOperationRules (structure Before = Before structure S = S val definitions = definitions val name = "s")
  structure Product = CutOperationRules (structure Before = Before structure S = S val definitions = definitions val name = "m")
  open Terms S Sum.Tools.Rules Sum.Tools Names ArithmeticNames CutNames CutOperationNames DistributiveNames
  val [f, r, s, m, a, b, c, t, u, v, w, x, y, z] =
    List.map Variable ["f", "r", "s", "m", "a", "b", "c", "t", "u", "v", "w", "x", "y", "z"]
  val (is, from, less, le) = (Sum.is, Sum.from, Sum.less, Sum.le)
  val distributing = assume (distributes (f, r, s, m))
  (* for elements x, y, z of f: x * (y + z) is at most x * y + x * z, and the reverse *)
  fun sides (x', y', z') =
    let val (one, two) = both_sides (s, m) (#1 x', #1 y', #1 z')
        val th = is (And (le (one, two), le (two, one))) (Sum.on distributing [x', y', z'])
    in (and_left th, and_right th) end

  (* ---- the general law ---- *)
  val (plus, times) = (Combined (f, r, s), Combined (f, r, m))
  val (ab, ac, bc) = (times (a, b), times (a, c), plus (b, c))
  val (left, right) = (times (a, bc), plus (ab, ac))
  fun part h p = by [h] p
  (* from (inside (d o e) w): a proof from elements i, j with (inside d i), (inside e j) and w <= i o j. It is used for both
     operations, given by what CutOperationRules says about them. names: new names for i and j *)
  fun factors (product, value, out_of, both) (d, e) (w', one) (i, j) goal proof =
    let
      val w = #1 w'
      val first = from (In (w, both (d, e))) (fn w_in => out_of (d, e) (w, w_in) (i, j) (fn (i', j') => fn (in_d, in_e, less_ij) =>
        proof (i', j') (in_d, in_e) (Sum.to_le (w', product (i', j')) less_ij)))
      val second = from (least (f, r) w) (fn low =>
        let fun there d = by [low, #2 w'] (in_or_least (f, r) d w)
        in proof (w', w') (there d, there e) (Sum.lowest (w', product (w', w')) low) end)
    in by [one, first, second] goal end
  val in_sum = factors (Sum.product, Sum.value, Sum.out_of, plus)
  val in_product = factors (Product.product, Product.value, Product.out_of, times)
  (* from (u < t or u is least), with t <= i o j: (inside (d o e) u) *)
  fun put (into, both) (d, e) u (i, j) (in_d, in_e) small below =
    by [from (less (#1 u, #1 below)) (fn th => into (d, e) u (i, j) (in_d, in_e, th)), small, #2 u] (in_or_least (f, r) (both (d, e)) (#1 u))
  val put_sum = put (Sum.into, plus)
  val put_product = put (Product.into, times)

  val there = from (In (z, left)) (fn z_in => Product.out_of (a, bc) (z, z_in) ("x", "w") (fn (x', w') => fn (in_a, in_bc, less_xw) =>
    let
      val z' = Product.in_f (a, bc) (z, z_in)
      val goal = In (z, right)
    in in_sum (b, c) (w', in_bc) ("y", "v") goal (fn (y', v') => fn (in_b, in_c) => fn below =>
         let
           val yv = Sum.product (y', v')
           val (xy, xv) = (Product.product (x', y'), Product.product (x', v'))
           (* z < x * w <= x * (y + v) <= x * y + x * v *)
           val less_z = Sum.less_then_le (z', Product.product (x', w'), Product.product (x', yv)) less_xw (Product.keeps_right (x', w', yv) below)
           val less_z = Sum.less_then_le (z', Product.product (x', yv), Sum.product (xy, xv)) less_z (#1 (sides (x', y', v')))
         in Sum.nearer "u" (z', xy, xv) less_z (fn u' => fn small => fn less_z =>
              Sum.nearer "t" (z', xv, u') (Q.replace [Sum.turned (u', xv)] less_z (less (z, Sum.value (#1 xv, u)))) (fn t' => fn small' => fn less_z =>
                Sum.into (ab, ac) z' (u, t) (put_product (a, b) u' (#1 x', #1 y') (in_a, in_b) small xy,
                  put_product (a, c) t' (#1 x', #1 v') (in_a, in_c) small' xv,
                  Q.replace [Sum.turned (t', u')] less_z (less (z, Sum.value (u, t)))))) end) end))

  val back = from (In (z, right)) (fn z_in => Sum.out_of (ab, ac) (z, z_in) ("u", "t") (fn (u', t') => fn (in_ab, in_ac, less_ut) =>
    let
      val z' = Sum.in_f (ab, ac) (z, z_in)
      val goal = In (z, left)
    in in_product (a, b) (u', in_ab) ("x", "y") goal (fn (x', y') => fn (in_a, in_b) => fn below_u =>
         in_product (a, c) (t', in_ac) ("w", "v") goal (fn (w', v') => fn (in_a', in_c) => fn below_t =>
           let
             (* i: the larger one of x and w *)
             fun finish i' in_a (x_i, w_i) =
               let
                 val yv = Sum.product (y', v')
                 val (iy, iv) = (Product.product (i', y'), Product.product (i', v'))
                 val u_iy = use (Product.keeps_left (x', i', y') x_i) (use below_u (Sum.through (u', Product.product (x', y'), iy)))
                 val t_iv = use (Product.keeps_left (w', i', v') w_i) (use below_t (Sum.through (t', Product.product (w', v'), iv)))
                 val less_z = Sum.less_then_le (z', Sum.product (u', t'), Sum.product (iy, iv)) less_ut (Sum.keeps (u', iy, t', iv) u_iy t_iv)
                 val less_z = Sum.less_then_le (z', Sum.product (iy, iv), Product.product (i', yv)) less_z (#2 (sides (i', y', v')))
               in Product.nearer "q" (z', yv, i') (Q.replace [Product.turned (i', yv)] less_z (less (z, Product.value (#1 yv, #1 i')))) (fn q' => fn small => fn less_z =>
                    Product.into (a, bc) z' (#1 i', #1 q') (in_a, put_sum (b, c) q' (#1 y', #1 v') (in_b, in_c) small yv,
                      Q.replace [Product.turned (q', i')] less_z (less (z, Product.value (#1 i', #1 q'))))) end
             fun itself (t, t_in) = by [Sum.compare ((t, t_in), (t, t_in))] (le (t, t))
             val one = from (le (#1 x', #1 w')) (fn th => finish w' in_a' (th, itself w'))
             val two = from (le (#1 w', #1 x')) (fn th => finish x' in_a (itself x', th))
           in by [one, two, Sum.compare (x', w')] goal end)) end))
  val general =
    let val th = Q.from_elements (generalisation "z" (by [there, back] (Iff (In (z, left), In (z, right)))))
    in close general_names (is general_law (given (premises (f, r, s, m)) th)) end
end;

functor Distributive (structure Before : STAGE03 structure S : STAGE04 where type stage03 = Before.theorem
                      val definitions : Kernel.theorem list) :
sig
  val general : S.theorem                                  (* for all general_names: general_law *)
  val reals : S.theorem                                    (* real_law *)
end =
struct
  structure RN = RealNumbers (structure Before = Before structure S = S val definitions = definitions)
  structure General = DistributiveCuts (structure Before = Before structure S = S val definitions = definitions)
  open General
  val reals =
    let
      open FractionNames RealNames
      val known = List.take (RN.sum_of_fractions, 8) @ List.take (RN.product_of_fractions, 8) @ [RN.fractions_distribute]
      fun fit h th = case statement th of
          Implies (p, _) => modus_ponens (if statement h = p then h else is p h) th | _ => raise Fail "fit"
      val th = List.foldl (fn (h, th) => fit h th) (values general [Fractions, ByValue, FractionSum, FractionProduct, a, b, c]) known
    in is real_law (close ["a", "b", "c"] th) end
end;
