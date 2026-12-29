(* theory_chain/SetTheory/relations.ML: ordered pairs, relations and functions, proved in Stage04. Load after
   ../Stage04/named_terms.ML and ../Stage04/tautology.ML. Untrusted: each step is made by S.

   A relation is a class of ordered pairs. (s, t) says something about s and t only if both are sets; so the definitions
   below speak about sets. *)
structure RelationNames =
struct
  local
    open Terms Names
    fun new ts = L.other_than (List.concat (List.map variables_of_term ts))
    fun new_variables 0 _ = []
      | new_variables n ts = let val x = Variable (new ts) in x :: new_variables (n - 1) (x :: ts) end
    fun name (Variable x) = x | name _ = raise Fail "name"
    fun every xs p = List.foldr (fn (x, p) => Forall (name x, p)) p xs
    fun some xs p = List.foldr (fn (x, p) => Exists (name x, p)) p xs
    fun with2 ts f = case new_variables 2 ts of [x, y] => f (x, y) | _ => raise Fail "with2"
    fun with3 ts f = case new_variables 3 ts of [x, y, z] => f (x, y, z) | _ => raise Fail "with3"
  in
    (* z is (x, y) for sets x and y with p *)
    fun is_pair z (x, y) p = And (Set x, And (Set y, And (Equal (z, Ordered (x, y)), p)))
    (* {(x, y) | p (x, y)} for sets x and y. ts: the terms in p *)
    fun Pairs ts p = with3 ts (fn (x, y, z) => Class (name z, some [x, y] (is_pair z (x, y) (p (x, y)))))
    fun Relation f = with3 [f] (fn (x, y, z) => every [z] (Implies (In (z, f), some [x, y] (is_pair z (x, y) (Not False)))))
    (* for each set x there is at most one set y with ((x, y) in f) *)
    fun Function f = with3 [f] (fn (x, y, z) => every [x, y, z] (Implies (Set x, Implies (Set y, Implies (Set z,
      Implies (In (Ordered (x, y), f), Implies (In (Ordered (x, z), f), Equal (y, z))))))))
    fun Domain f = with2 [f] (fn (x, y) => Class (name x, some [y] (And (Set y, In (Ordered (x, y), f)))))
    fun Range f = with2 [f] (fn (x, y) => Class (name y, some [x] (And (Set x, In (Ordered (x, y), f)))))
    fun Inverse f = Pairs [f] (fn (x, y) => In (Ordered (y, x), f))
    fun Product (a, b) = Pairs [a, b] (fn (x, y) => And (In (x, a), In (y, b)))
    (* x to g(f(x)) *)
    fun Composition (g, f) = Pairs [g, f] (fn (x, z) =>
      let val y = Variable (new [g, f, x, z]) in some [y] (And (Set y, And (In (Ordered (x, y), f), In (Ordered (y, z), g)))) end)
  end
end;

(* All theorems are closed: "for all" stands before the free variables, in the order of the comments. Q.put of
   ../Stage04/equality.ML puts terms for them. *)
functor Relations (structure Before : STAGE03 structure S : STAGE04 where type stage03 = Before.theorem
                   val definitions : Kernel.theorem list) =
struct
  structure Q = TermEquality (structure Before = Before structure S = S val definitions = definitions)
  structure N = NamedTerms (structure Before = Before structure S = S val definitions = definitions)
  local
    structure Rules = TermRules (S)
    structure T = Tautologies (S)
    open Terms S Rules Names RelationNames
    fun use a f = modus_ponens a f
    val by = T.by
    fun close xs th = List.foldr (fn (x, th) => generalisation x th) th xs
    fun given ps th = List.foldr (fn (p, th) => discharge p th) th ps
    fun chain ps q = List.foldr Implies q ps
    val v = Variable
    (* terms for the variables of a closed theorem; the names of bound variables as in the formula given *)
    fun at ts th p = Q.replace [] (List.foldl (fn (t, th) => Q.put t th) th ts) p
    (* from (exists y p) and a proof of r from p, with x for y: r. x is new *)
    fun take x c proof =
      case statement c of
        Implies (Forall (y, Implies (p, False)), False) =>
          let val q = substitute (v x, y, p)
          in exists_elim (Q.replace [] c (Exists (x, q))) (proof (assume q)) end
      | _ => raise Fail "take"
    (* from p[t/x], perhaps with other names for bound variables: (exists x p) *)
    fun witness (t, x, p) th = exists_intro (t, x, p) (Q.replace [] th (substitute (t, x, p)))
    val [a, b, c, d, f, g, x, y, z] = List.map v ["a", "b", "c", "d", "f", "g", "x", "y", "z"]
    val [u, w] = List.map v ["u", "w"]
    fun set t = assume (Set t)
    fun turned e = Q.symmetric e

    (* s is a set: ((s in {t, r}) iff ((s = t) or (s = r))) *)
    fun in_pair (s, t, r) = by [N.member (s, Pair (t, r))] (Implies (Set s, Iff (In (s, Pair (t, r)), Or (Equal (s, t), Equal (s, r)))))
    fun pair_set (s, t) = N.pair_is_set (s, t)
    fun in_equal t (s, r) = let val e = Equal (s, r) in discharge e (Q.equivalent [assume e] (In (t, s), In (t, r))) end
    val equal_pairs = Equal (Ordered (a, b), Ordered (c, d))
    val sets = List.map Set [a, b, c, d]
    val are_sets = List.map assume sets
    fun same_elements e t = Q.equivalent [e] (In (t, Ordered (a, b)), In (t, Ordered (c, d)))
    val first =
      by (are_sets @ [pair_set (c, c), in_pair (Single c, Single a, Pair (a, b)), in_pair (Single c, Single c, Pair (c, d)),
          same_elements (assume equal_pairs) (Single c), Q.reflexive (Single c), in_equal a (Single c, Single a), in_equal a (Single c, Pair (a, b)),
          in_pair (a, a, a), in_pair (a, a, b), Q.reflexive a, in_pair (a, c, c)]) (Equal (a, c))
    (* b is c or d, from the other pair *)
    fun second (a, b) (c, d) same =
      by (are_sets @ [pair_set (a, b), in_pair (Pair (a, b), Single a, Pair (a, b)), in_pair (Pair (a, b), Single c, Pair (c, d)),
          same, Q.reflexive (Pair (a, b)), in_equal b (Pair (a, b), Single c), in_equal b (Pair (a, b), Pair (c, d)),
          in_pair (b, a, b), Q.reflexive b, in_pair (b, c, c), in_pair (b, c, d)]) (Or (Equal (b, c), Equal (b, d)))
  in
    (* a, b, c, d: if they are sets, ((a, b) = (c, d)) gives ((a = c) and (b = d)) *)
    val ordered_equal =
      let
        val e = assume equal_pairs
        val one = second (a, b) (c, d) (same_elements e (Pair (a, b)))
        val two = second (c, d) (a, b) (by [same_elements e (Pair (c, d))] (Iff (In (Pair (c, d), Ordered (c, d)), In (Pair (c, d), Ordered (a, b)))))
        (* b = c = a = d *)
        val (bc, da) = (Equal (b, c), Equal (d, a))
        val round = given [bc, da] (Q.transitive (assume bc) (Q.transitive (turned first) (turned (assume da))))
        val back = given [Equal (d, b)] (turned (assume (Equal (d, b))))
      in close ["a", "b", "c", "d"] (given (sets @ [equal_pairs]) (by [first, one, two, round, back] (And (Equal (a, c), Equal (b, d))))) end

    (* for sets s and t: (((s, t) in Pairs ts p) iff p (s, t)). ts: variables, without a, b, x, y *)
    fun in_pairs ts p =
      let
        val (inside, whole) = (In (Ordered (a, b), Pairs ts p), p (a, b))
        val law = N.member (Ordered (a, b), Pairs ts p)
        fun body (x, y) = is_pair (Ordered (a, b)) (x, y) (p (x, y))
        val some = Exists ("x", Exists ("y", body (x, y)))
        val law = Q.replace [] law (Iff (inside, And (Set (Ordered (a, b)), some)))
        val there = take "x" (assume some) (fn h => take "y" h (fn h =>
          let
            fun part q = by [h] q
            val equal = at [a, b, x, y] ordered_equal (chain [Set a, Set b, Set x, Set y, Equal (Ordered (a, b), Ordered (x, y))] (And (Equal (a, x), Equal (b, y))))
            val both = by [h, set a, set b, equal] (And (Equal (a, x), Equal (b, y)))
          in Q.replace [and_left both, and_right both] (part (p (x, y))) whole end))
        val back = witness (a, "x", Exists ("y", body (x, y))) (witness (b, "y", body (a, y))
          (by [set a, set b, Q.reflexive (Ordered (a, b)), assume whole] (body (a, b))))
        val is_set = by [N.ordered_is_set (a, b), set a, set b] (Set (Ordered (a, b)))
      in close ["a", "b"] (given [Set a, Set b] (by [law, is_set, discharge some there, discharge whole back] (Iff (inside, whole)))) end

    (* every class Pairs ts p is a relation *)
    fun pairs_relation ts p =
      let
        val c = Pairs ts p
        val whole = Exists ("x", Exists ("y", is_pair z (x, y) (p (x, y))))
        val law = Q.replace [] (N.member (z, c)) (Iff (In (z, c), And (Set z, whole)))
        fun result (x, y) = is_pair z (x, y) (Not False)
        val th = take "x" (assume whole) (fn h => take "y" h (fn h =>
          witness (x, "x", Exists ("y", result (x, y))) (witness (y, "y", result (x, y)) (by [h] (result (x, y))))))
        val goal = Implies (In (z, c), Exists ("x", Exists ("y", result (x, y))))
      in Q.replace [] (generalisation "z" (by [law, discharge whole th] goal)) (Relation c) end

    (* f, a, b: for sets a and b, (((a, b) in the inverse of f) iff ((b, a) in f)) *)
    val in_inverse = close ["f"] (in_pairs [f] (fn (x, y) => In (Ordered (y, x), f)))
    (* c, d, a, b: for sets a and b, (((a, b) in the product of c and d) iff ((a in c) and (b in d))) *)
    val in_product = close ["c", "d"] (in_pairs [c, d] (fn (x, y) => And (In (x, c), In (y, d))))
    fun between (x, z) = let val y = L.other_than (List.concat (List.map variables_of_term [g, f, x, z]))
      in Exists (y, And (Set (v y), And (In (Ordered (x, v y), f), In (Ordered (v y, z), g)))) end
    (* g, f, a, b: for sets a and b, (((a, b) in the composition) iff there is a set y with ((a, y) in f) and ((y, b) in g)) *)
    val in_composition = close ["g", "f"] (in_pairs [g, f] between)

    fun holds f (x, y) = In (Ordered (x, y), f)
    (* f is a function; x, y, z are sets: ((x, y) in f) and ((x, z) in f) give (y = z) *)
    fun only f (x, y, z) =
      at [x, y, z] (assume (Function f)) (chain [Set x, Set y, Set z, holds f (x, y), holds f (x, z)] (Equal (y, z)))
    (* f, x, y: if f is a function, x and y are sets and ((x, y) in f), then (f(x) = y) *)
    val value =
      let
        val p = And (Set z, holds f (x, z))
        val premises = [Function f, Set x, Set y, holds f (x, y)]
        val known = List.map assume premises
        val unique = generalisation "z" (by (only f (x, z, y) :: known) (Implies (p, Equal (z, y))))
        val th = N.the_only (y, "z", p) (by known (And (Set y, holds f (x, y)))) unique
      in close ["f", "x", "y"] (given premises (Q.replace [] th (Equal (Value (f, x), y)))) end
    fun value_is (f, x, y) =
      at [f, x, y] value (chain [Function f, Set x, Set y, holds f (x, y)] (Equal (Value (f, x), y)))

    (* ((x in the domain of f) iff (x is a set, and there is a set y with ((x, y) in f))) *)
    fun domain (f, x) = Q.replace [] (N.member (x, Domain f))
      (Iff (In (x, Domain f), And (Set x, Exists ("y", And (Set y, holds f (x, y))))))
    (* f, x: if f is a function and x is in its domain, then f(x) is a set and ((x, f(x)) in f) *)
    val at_value =
      let
        val premises = [Function f, In (x, Domain f)]
        val known = domain (f, x) :: List.map assume premises
        val goal = And (Set (Value (f, x)), holds f (x, Value (f, x)))
        val th = take "y" (by known (Exists ("y", And (Set y, holds f (x, y))))) (fn h =>
          let val equal = by (value_is (f, x, y) :: h :: known) (Equal (Value (f, x), y))
          in Q.replace [equal] h goal end)
      in close ["f", "x"] (given premises th) end
    fun value_in (f, x) =
      at [f, x] at_value (chain [Function f, In (x, Domain f)] (And (Set (Value (f, x)), holds f (x, Value (f, x)))))

    fun same_pairs (f, g) = Forall ("x", Forall ("y", Implies (Set x, Implies (Set y, Iff (holds f (x, y), holds g (x, y))))))
    (* f, g: two relations with the same pairs are equal *)
    val relations_equal =
      let
        val premises = [Relation f, Relation g, same_pairs (f, g)]
        val known = List.map assume premises
        val pairs = all_elim y (all_elim x (assume (same_pairs (f, g))))
        fun part (f, g) =
          let
            val pair = at [z] (assume (Relation f)) (Implies (In (z, f), Exists ("x", Exists ("y", is_pair z (x, y) (Not False)))))
            val h = assume (In (z, f))
          in discharge (In (z, f)) (take "x" (use h pair) (fn e => take "y" e (fn e =>
               let
                 val equal = by [e] (Equal (z, Ordered (x, y)))
                 val there = Q.equivalent [equal] (In (z, f), holds f (x, y))
                 val back = Q.equivalent [equal] (In (z, g), holds g (x, y))
               in by [e, h, there, back, pairs] (In (z, g)) end))) end
        val both = by [part (f, g), part (g, f)] (Iff (In (z, f), In (z, g)))
      in close ["f", "g"] (given premises (Q.from_elements (generalisation "z" both))) end

    fun same_values (f, g) = Forall ("x", Implies (In (x, Domain f), Equal (Value (f, x), Value (g, x))))
    (* f, g: two functions with the same domain and the same values are equal (both are relations) *)
    val functions_equal =
      let
        val domains = Equal (Domain f, Domain g)
        val functions = [Function f, Function g, domains]
        val same = assume domains
        val here = Q.equivalent [same] (In (x, Domain f), In (x, Domain g))
        val values = all_elim x (assume (same_values (f, g)))
        (* from ((x, y) in f): ((x, y) in g) *)
        fun part (f, g) values =
          let
            val h = assume (holds f (x, y))
            val known = [h, set x, set y, here] @ List.map assume functions
            val some = witness (y, "y", And (Set y, holds f (x, y))) (by known (And (Set y, holds f (x, y))))
            val inside = by (domain (f, x) :: some :: known) (In (x, Domain f))
            val equal = Q.transitive (turned (use inside values)) (by (value_is (f, x, y) :: known) (Equal (Value (f, x), y)))
            val at_g = by (value_in (g, x) :: inside :: known) (holds g (x, Value (g, x)))
          in discharge (holds f (x, y)) (Q.replace [equal] at_g (holds g (x, y))) end
        val values' = discharge (In (x, Domain g)) (turned (by [values, here, assume (In (x, Domain g))] (Equal (Value (f, x), Value (g, x)))))
        val pairs = given [Set x, Set y] (by [part (f, g) values, part (g, f) values'] (Iff (holds f (x, y), holds g (x, y))))
        val relations = [Relation f, Relation g]
        val th = at [f, g] relations_equal (chain (relations @ [same_pairs (f, g)]) (Equal (f, g)))
        val equal = use (close ["x", "y"] pairs) (by (th :: List.map assume relations) (Implies (same_pairs (f, g), Equal (f, g))))
      in close ["f", "g"] (given (relations @ functions @ [same_values (f, g)]) equal) end

    fun composed (x, z) = at [g, f, x, z] in_composition
      (chain [Set x, Set z] (Iff (holds (Composition (g, f)) (x, z), Exists ("u", And (Set u, And (holds f (x, u), holds g (u, z)))))))
    (* g, f: the composition of two functions is a function *)
    val composition_function =
      let
        val h = Composition (g, f)
        val premises = [Function g, Function f, Set x, Set y, Set z, holds h (x, y), holds h (x, z)]
        val known = List.map assume premises
        fun middle z = by (composed (x, z) :: known) (Exists ("u", And (Set u, And (holds f (x, u), holds g (u, z)))))
        val th = take "u" (middle y) (fn one => take "w" (middle z) (fn two =>
          let
            val equal = by (only f (x, u, w) :: one :: two :: known) (Equal (u, w))
            val moved = Q.equivalent [equal] (holds g (u, y), holds g (w, y))
          in by (only g (w, y, z) :: moved :: one :: two :: known) (Equal (y, z)) end))
        val inner = [Set x, Set y, Set z, holds h (x, y), holds h (x, z)]
      in close ["g", "f"] (given [Function g, Function f] (Q.replace [] (close ["x", "y", "z"] (given inner th)) (Function h))) end
    (* g, f, x: if x is in the domain of f and f(x) in the domain of g, then the composition has the value g(f(x)) at x *)
    val composition_value =
      let
        val h = Composition (g, f)
        val (one, two) = (Value (f, x), Value (g, Value (f, x)))
        val premises = [Function g, Function f, In (x, Domain f), In (one, Domain g)]
        val known = List.map assume premises
        val at_f = by (value_in (f, x) :: known) (And (Set one, holds f (x, one)))
        val at_g = by (value_in (g, one) :: known) (And (Set two, holds g (one, two)))
        val middle = witness (one, "u", And (Set u, And (holds f (x, u), holds g (u, two))))
                       (by [at_f, at_g] (And (Set one, And (holds f (x, one), holds g (one, two)))))
        val is_function = at [g, f] composition_function (chain [Function g, Function f] (Function h))
        val x_set = by (domain (f, x) :: known) (Set x)
        val equal = by (value_is (h, x, two) :: is_function :: composed (x, two) :: middle :: x_set :: at_g :: known) (Equal (Value (h, x), two))
      in close ["g", "f", "x"] (given premises equal) end
  end
end;
