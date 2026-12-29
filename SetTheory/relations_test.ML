(* theory_chain/SetTheory/relations_test.ML: the statements of relations.ML, and a function for which they can be used. Load
   after relations.ML, ../Stage04/to_stage03.ML, ../Stage04/without_names.ML and ../Stage01/kernel_test.ML (check, refused, finish).
   Each theorem is proved in Stage04, and again without defined names. The translation to
   Stage03 is not run here: it takes minutes. ../Stage04/kernel_test.ML runs it for small proofs. *)
functor RelationTests (structure Before : STAGE03 structure C : STAGE04 where type stage03 = Before.theorem
                       val translated : C.theorem -> bool) =
struct
  structure X = Relations (structure Before = Before structure S = C val definitions = [])
  structure T = Tautologies (C)
  open Terms Names RelationNames
  val [a, b, c, d, f, g, x, y] = List.map Variable ["a", "b", "c", "d", "f", "g", "x", "y"]
  fun chain ps q = List.foldr Implies q ps
  fun inside f (x, y) = In (Ordered (x, y), f)
  fun every xs p = List.foldr Forall p xs
  val statements =
    [("equal pairs", X.ordered_equal, every ["a", "b", "c", "d"] (chain [Set a, Set b, Set c, Set d, Equal (Ordered (a, b), Ordered (c, d))]
        (And (Equal (a, c), Equal (b, d))))),
     ("the inverse", X.in_inverse, every ["f", "a", "b"] (chain [Set a, Set b] (Iff (inside (Inverse f) (a, b), inside f (b, a))))),
     ("the product", X.in_product, every ["c", "d", "a", "b"] (chain [Set a, Set b]
        (Iff (inside (Product (c, d)) (a, b), And (In (a, c), In (b, d)))))),
     ("the value of a function", X.value, every ["f", "x", "y"] (chain [Function f, Set x, Set y, inside f (x, y)] (Equal (Value (f, x), y)))),
     ("the pair with the value", X.at_value, every ["f", "x"] (chain [Function f, In (x, Domain f)]
        (And (Set (Value (f, x)), inside f (x, Value (f, x)))))),
     ("equal relations", X.relations_equal, every ["f", "g"] (chain [Relation f, Relation g,
        every ["x", "y"] (chain [Set x, Set y] (Iff (inside f (x, y), inside g (x, y))))] (Equal (f, g)))),
     ("equal functions", X.functions_equal, every ["f", "g"] (chain [Relation f, Relation g, Function f, Function g,
        Equal (Domain f, Domain g), Forall ("x", Implies (In (x, Domain f), Equal (Value (f, x), Value (g, x))))] (Equal (f, g)))),
     ("the composition is a function", X.composition_function, every ["g", "f"] (chain [Function g, Function f] (Function (Composition (g, f))))),
     ("the value of a composition", X.composition_value, every ["g", "f", "x"] (chain [Function g, Function f, In (x, Domain f),
        In (Value (f, x), Domain g)] (Equal (Value (Composition (g, f), x), Value (g, Value (f, x))))))]
  (* the class of all pairs (x, x) is a function, and its value at the empty class is the empty class *)
  val same = Pairs [] Equal
  val in_same = X.in_pairs [] Equal                           (* a, b: for sets, (((a, b) in same) iff (a = b)) *)
  fun at ts th p = X.Q.replace [] (List.foldl (fn (t, th) => X.Q.put t th) th ts) p
  val same_function =
    let
      val z = Variable "z"
      fun law y = at [x, y] in_same (chain [Set x, Set y] (Iff (inside same (x, y), Equal (x, y))))
      val premises = [Set x, Set y, Set z, inside same (x, y), inside same (x, z)]
      val known = List.map C.assume premises
      val equal = X.Q.transitive (X.Q.symmetric (T.by (law y :: known) (Equal (x, y)))) (T.by (law z :: known) (Equal (x, z)))
      val th = List.foldr (fn (p, th) => C.discharge p th) equal premises
    in X.Q.replace [] (List.foldr (fn (x, th) => C.generalisation x th) th ["x", "y", "z"]) (Function same) end
  val same_value =
    let
      val e = EmptyClass
      val pair = at [e, e] in_same (chain [Set e, Set e] (Iff (inside same (e, e), Equal (e, e))))
      val value = at [same, e, e] X.value (chain [Function same, Set e, Set e, inside same (e, e)] (Equal (Value (same, e), e)))
    in T.by [pair, value, same_function, X.N.empty_is_set, X.Q.reflexive e] (Equal (Value (same, e), e)) end
  fun rules system =
    let
      fun test (name, th, p) = check (system ^ ": " ^ name) (List.null (C.assumptions th) andalso C.statement th = p andalso translated th)
    in
      List.app test statements;
      test ("a class of pairs is a relation", X.pairs_relation [] Equal, Relation same);
      test ("the class of all pairs (x, x) is a function", same_function, Function same);
      test ("its value at the empty class", same_value, Equal (Value (same, EmptyClass), EmptyClass))
    end
end;
structure RelationsInStage04 = RelationTests (structure Before = Stage03 structure C = Stage04 fun translated _ = true);
val _ = RelationsInStage04.rules "relations, Stage04";
structure Before = Stage03WithoutNames (Stage03);
structure Nameless = Stage04WithoutNames (structure S = Stage03 structure Before = Before structure K = Stage04);
structure RelationsWithoutNames = RelationTests (structure Before = Before structure C = Nameless
  fun translated th = Stage04.statement (Nameless.result th) = Nameless.translation (Nameless.statement th));
val _ = RelationsWithoutNames.rules "relations, Stage04 without names";
val _ = finish ();
