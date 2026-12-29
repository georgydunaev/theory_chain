(* theory_chain/SetTheory/sequents.ML: the theorem that justifies Stage01 (2.2 in ../STEPS.txt), proved in Stage04. Load after
   quantifiers.ML. Untrusted: each step is made by S.

   The definitions are those of ../Stage00/workshop/deduction/logic.ML. The proof on paper is in ../Stage01/THEOREM.md. *)
structure SequentNames =
struct
  local
    open Terms Names Symbols CodeNames QuantifierNames
    val v = Variable
    val (i, p, q, r, l, m) = (v "i", v "p", v "q", v "r", v "l", v "m")
    fun all_of ps = case List.rev ps of last :: rest => List.foldl And last rest | [] => Not False
    fun clause xs side premises result : Clauses.clause = {variables = xs, side = all_of side, premises = premises, result = result}
    fun ins c ts = List.map (fn t => In (t, c)) ts
    val x = "seq.x"
  in
    (* finite lists of formulas *)
    fun list_clauses f = [clause [] [] [] Nil, clause ["p", "l"] (ins f [p]) [l] (Cons (p, l))]
    (* (x, l): the formula x occurs in the list l. ls: the class of lists *)
    fun occurs_clauses (f, ls) =
      [clause ["p", "l"] (ins f [p] @ ins ls [l]) [] (Ordered (p, Cons (p, l))),
       clause ["p", "q", "l"] (ins f [p, q] @ ins ls [l]) [Ordered (p, l)] (Ordered (p, Cons (q, l)))]
    (* each formula in l is in m, and: the variable i is free in no formula in l. f: the class of formulas. oc, nf: the classes
       "occurs in", "not free" *)
    fun each_formula f l oc p = Forall (x, Implies (In (v x, f), Implies (In (Ordered (v x, l), oc), p)))
    fun contained (f, oc) (l, m) = each_formula f l oc (In (Ordered (v x, m), oc))
    fun free_in_none (f, oc, nf) (i, l) = each_formula f l oc (In (Ordered (i, v x), nf))
    (* (l, x): x is provable from the assumptions in the list l, by the rules in ../Stage01/kernel.ML. s: the axioms of set
       theory. The first six clauses are the axioms of Stage00 *)
    fun sequent_clauses (w, f, nf, ff, su) (ls, oc, s) =
      let
        fun at_list ({variables, side, premises, result} : Clauses.clause) : Clauses.clause =
          {variables = "l" :: variables, side = And (In (l, ls), side), premises = premises, result = Ordered (l, result)}
        val all = proof_clauses (w, f, nf, ff, su) (s, w)
      in List.map at_list (List.take (all, 4) @ [List.nth (all, 5), List.nth (all, 6)]) @
         [clause ["l", "p"] (ins ls [l] @ ins f [p] @ [In (Ordered (p, l), oc)]) [] (Ordered (l, p)),
          clause ["l", "p", "q"] (ins ls [l] @ ins f [p, q]) [Ordered (l, p), Ordered (l, To (p, q))] (Ordered (l, q)),
          clause ["l", "i", "p"] (ins ls [l] @ ins w [i] @ ins f [p] @ [free_in_none (f, oc, nf) (i, l)]) [Ordered (l, p)] (Ordered (l, All (i, p))),
          clause ["l", "p", "q"] (ins ls [l] @ ins f [p, q]) [Ordered (Cons (p, l), q)] (Ordered (l, To (p, q))),
          clause ["l", "m", "p"] (ins ls [l, m] @ ins f [p] @ [contained (f, oc) (l, m)]) [Ordered (l, p)] (Ordered (m, p))] end
    (* (l, (x, y)): the translation: y is (an -> (... -> (a1 -> x))) for the list l = a1, ..., an *)
    fun implication_clauses (f, ls) =
      [clause ["p"] (ins f [p]) [] (Triple (Nil, p, p)),
       clause ["p", "l", "q", "r"] (ins f [p] @ ins ls [l] @ ins f [q, r]) [Triple (l, To (p, q), r)] (Triple (Cons (p, l), q, r))]

    local
      val (w, f, nf, ff, su, ls, oc, s) = (v "w", v "f", v "nf", v "ff", v "su", v "ls", v "oc", v "s")
      val lists = symbol "lists" ["f"] (Clauses.Least (list_clauses f))
      val occurs = symbol "occurs" ["f", "ls"] (Clauses.Least (occurs_clauses (f, ls)))
      val sequents = symbol "sequents" ["w", "f", "nf", "ff", "su", "ls", "oc", "s"] (Clauses.Least (sequent_clauses (w, f, nf, ff, su) (ls, oc, s)))
      val implication = symbol "implication" ["f", "ls"] (Clauses.Least (implication_clauses (f, ls)))
    in
      fun Lists f = lists [f]
      fun Occurs (f, ls) = occurs [f, ls]
      fun Sequents (w, f, nf, ff, su) (ls, oc, s) = sequents [w, f, nf, ff, su, ls, oc, s]
      fun Implication (f, ls) = implication [f, ls]
    end
    (* the logic of Stage01, and the translation, for the formulas with variables from w *)
    fun Stage01Theorems w s =
      let val f = QFormulas w
          val ls = Lists f
      in Sequents (w, f, NotFree w, FreeFor (w, f, NotFree w), Substitution (w, f)) (ls, Occurs (f, ls), s) end
    fun Translated w = Implication (QFormulas w, Lists (QFormulas w))
  end
end;

functor SequentTheorems (structure Before : STAGE03 structure S : STAGE04 where type stage03 = Before.theorem
                         val definitions : Kernel.theorem list) :
sig
  (* w: for each list l of formulas and each formula x there is a translation: (exists y (y is a formula and (l, x, y) is in
     Translated)) *)
  val implication_exists : S.theorem
  (* w, s, l, x: for sets l and x, if x is provable from l in Stage01, then l is a list of formulas, x is a formula, and each
     translation y of l and x is provable in Stage00 *)
  val stage01_to_stage00 : S.theorem
  (* w, s, x: for a set x, if x is provable from the empty list in Stage01, then x is provable in Stage00 *)
  val nothing_new : S.theorem
end =
struct
  (* the names k.l, k.x, ... are for variables of the statements that are proved by induction. No clause uses them *)
  structure QT = Quantifiers (structure Before = Before structure S = S val definitions = definitions)
  structure H = Hilbert (structure Before = Before structure S = S val definitions = definitions)
  structure C = Codes (structure Before = Before structure S = S val definitions = definitions)
  structure X = Relations (structure Before = Before structure S = S val definitions = definitions)
  structure I = Inductive (structure Before = Before structure S = S val definitions = definitions)
  open Terms S Names H QuantifierNames SequentNames
  val (nf, ff, su, s, ls, oc, im, pr, sq) = (v "nf", v "ff", v "su", v "s", v "ls", v "oc", v "im", v "pr", v "sq")
  val (j, r, l, m) = (v "j", v "r", v "l", v "m")
  val (x, y, z) = (v "k.x", v "k.y", v "k.z")
  val base = (w, f, nf, ff, su)
  fun formula_in t = In (t, f)
  fun list_in t = In (t, ls)

  val theorems = I.assumed pr (proof_clauses base (s, w))
  val lists = I.assumed ls (list_clauses f)
  val occurs = I.assumed oc (occurs_clauses (f, ls))
  val implication = I.assumed im (implication_clauses (f, ls))
  val sequents = I.assumed sq (sequent_clauses base (ls, oc, s))

  (* ---- sets ---- *)
  fun code_set n ts = values (List.nth (C.sets, n)) ts
  fun set_from c t = discharge (In (t, c)) (N.element_is_set (assume (In (t, c))))
  (* for variables in f, ls or w: they are sets *)
  fun sets_of ts = List.concat (List.map (fn t => [set_from f t, set_from ls t, set_from w t]) ts)
  fun pair_set (s, t) = is (chain [Set s, Set t] (Set (Ordered (s, t)))) (N.ordered_is_set (s, t))
  fun triple_set (s, t, r) = [pair_set (t, r), pair_set (s, Ordered (t, r))]
  fun pair_parts (s, t) (s', t') =
    is (chain [Set s, Set t, Set s', Set t', Equal (Ordered (s, t), Ordered (s', t'))] (And (Equal (s, s'), Equal (t, t'))))
      (values X.ordered_equal [s, t, s', t'])
  (* the parts of equal triples of sets *)
  fun triple_parts (s, t, r) (s', t', r') =
    [pair_set (t, r), pair_set (t', r'), pair_parts (s, Ordered (t, r)) (s', Ordered (t', r')), pair_parts (t, r) (t', r')]
  fun codes_law name ts = values (#2 (valOf (List.find (fn (n, _) => n = name) (C.equal_parts @ C.different)))) ts
  fun turned (s, t) = discharge (Equal (s, t)) (Q.symmetric (assume (Equal (s, t))))
  fun cons_list (p, l) = by [values (List.nth (#closed lists, 1)) [p, l], code_set 6 [p, l], set_from f p, set_from ls l]
    (chain [formula_in p, list_in l] (list_in (Cons (p, l))))
  val nil_list = by [List.nth (#closed lists, 0), code_set 5 []] (list_in Nil)

  (* ---- "(l, x) holds": the translation of l and x is provable in Stage00 ---- *)
  fun holds (l, x) = Forall ("k.y", chain [formula_in y, In (Triple (l, x, y), im)] (In (y, pr)))
  (* as prove, but it also opens quantifiers after premises, up to a formula (holds ...) or an existence statement *)
  fun prove_holds goal proof =
    let
      fun open_goal p known =
        case p of
          Implies (Forall _, False) => is p (proof (List.rev known))
        | Implies (h, q) => discharge h (open_goal q (assume h :: known))
        | Forall ("k.y", _) => is p (proof (List.rev known))
        | Forall (x, q) => generalisation x (open_goal q known)
        | _ => is p (proof (List.rev known))
    in open_goal goal [] end

  (* p in f: ((nil, p) holds iff p is provable) *)
  val nil_there =
    let
      val hyps = [formula_in p, holds (Nil, p)]
      val known = List.map assume hyps
    in close ["p"] (given hyps (by (values (List.last known) [p] :: values (List.nth (#closed implication, 0)) [p] :: code_set 5 [] ::
         triple_set (Nil, p, p) @ sets_of [p] @ known) (In (p, pr)))) end
  val (p', q', r', l') = (v "p'", v "q'", v "r'", v "l'")
  val nil_back =
    let
      val hyps = [formula_in p, In (p, pr)]
      val known = List.map assume hyps
      val here = [formula_in y, In (Triple (Nil, p, y), im)]
      val hs = List.map assume here
      val basic = code_set 5 [] :: sets_of [p, y, p', q', r', l'] @ known @ hs
      val th = use (List.last hs) (I.by_cases implication (implication_clauses (f, ls)) (Triple (Nil, p, y)) (In (y, pr)) (fn n => fn h =>
        case n of
          0 =>
            let
              val equal = by (h :: triple_parts (Nil, p, y) (Nil, p', p') @ basic) (And (Equal (p, p'), Equal (y, p')))
              val same = Q.transitive (and_left equal) (Q.symmetric (and_right equal))
            in Q.replace [same] (List.nth (known, 1)) (In (y, pr)) end
        | _ => by (h :: code_set 6 [p', l'] :: codes_law "nil and cons" [p', l'] ::
                 triple_parts (Nil, p, y) (Cons (p', l'), q', r') @ basic) (In (y, pr))))
    in close ["p"] (given hyps (generalisation "k.y" (given here th))) end
  (* p, l, q: for formulas p and q and a list l, ((cons (p, l), q) holds iff (l, (p -> q)) holds) *)
  val cons_hyps = [formula_in p, list_in l, formula_in q]
  val cons_there =
    let
      val h = holds (Cons (p, l), q)
      val known = List.map assume (cons_hyps @ [h, formula_in y, In (Triple (l, To (p, q), y), im)])
      val th = by (values (assume h) [y] :: values (List.nth (#closed implication, 1)) [p, l, q, y] :: code_set 6 [p, l] ::
        triple_set (Cons (p, l), q, y) @ sets_of [p, l, q, y] @ known) (In (y, pr))
    in close ["p", "l", "q"] (given (cons_hyps @ [h]) (generalisation "k.y" (given [formula_in y, In (Triple (l, To (p, q), y), im)] th))) end
  val cons_back =
    let
      val h = holds (l, To (p, q))
      val here = [formula_in y, In (Triple (Cons (p, l), q, y), im)]
      val known = List.map assume (cons_hyps @ [h] @ here)
      val basic = code_set 6 [p, l] :: sets_of [p, l, q, y, p', q', r', l'] @ known
      val th = use (List.last known) (I.by_cases implication (implication_clauses (f, ls)) (Triple (Cons (p, l), q, y)) (In (y, pr)) (fn n => fn k =>
        case n of
          0 => by (k :: code_set 5 [] :: codes_law "nil and cons" [p, l] :: turned (Cons (p, l), Nil) ::
                 triple_parts (Cons (p, l), q, y) (Nil, p', p') @ basic) (In (y, pr))
        | _ =>
            let
              val equal = by (k :: code_set 6 [p', l'] :: codes_law "cons" [p, l, p', l'] ::
                triple_parts (Cons (p, l), q, y) (Cons (p', l'), q', r') @ basic)
                (And (Equal (l, l'), And (Equal (p, p'), And (Equal (q, q'), Equal (y, r')))))
              fun part n = if n = 0 then and_left equal else if n = 1 then and_left (and_right equal)
                           else if n = 2 then and_left (and_right (and_right equal)) else and_right (and_right (and_right equal))
              val moved = Q.replace (List.map Q.symmetric (List.tabulate (4, part))) (by [k] (In (Triple (l', To (p', q'), r'), im)))
                            (In (Triple (l, To (p, q), y), im))
            in by (values (assume h) [y] :: moved :: known) (In (y, pr)) end))
    in close ["p", "l", "q"] (given (cons_hyps @ [h]) (generalisation "k.y" (given here th))) end

  (* ---- induction over lists. step: from the premises "p is a formula", "l is a list", the property of l ---- *)
  fun over_lists property first step =
    let val goals = #goals lists ("l", property l)
    in #induction lists ("l", property l) [prove_holds (hd goals) first, prove_holds (List.nth (goals, 1)) step] end
  fun to_cons (p, l, q) known th = by (values cons_back [p, l, q] :: th :: known) (holds (Cons (p, l), q))
  fun from_cons (p, l, q) known = by (values cons_there [p, l, q] :: known) (holds (l, To (p, q)))
  fun pr_logic known = logic pr (#closed theorems) known

  (* a theorem of Stage00 holds with each list *)
  val theorem_holds = over_lists (fn l => Forall ("k.x", chain [formula_in x, In (x, pr)] (holds (l, x))))
    (fn known => by (values nil_back [x] :: known) (holds (Nil, x)))
    (fn known =>
      let val inside = [formula known (T (V p, V x)), #lifted (pr_logic known) (V p, V x) (by known (In (x, pr)))]
          val at_l = by (known) (Forall ("k.x", chain [formula_in x, In (x, pr)] (holds (l, x))))
      in to_cons (p, l, x) known (by (values at_l [To (p, x)] :: inside @ known) (holds (l, To (p, x)))) end)
  fun by_theorem known l c th =                            (* th: the code c is in pr *)
    by (values theorem_holds [l, term c] :: formula known c :: th :: known) (holds (l, term c))
  (* modus ponens *)
  fun mp_property l = Forall ("k.x", Forall ("k.z", chain [formula_in x, formula_in z, holds (l, To (x, z)), holds (l, x)] (holds (l, z))))
  val mp_holds = over_lists mp_property
    (fn known =>
      let val at_pr = #mp (pr_logic known) (V x, V z) (by (values nil_there [x] :: known) (In (x, pr)))
                        (by (values nil_there [To (x, z)] :: formula known (T (V x, V z)) :: known) (In (To (x, z), pr)))
      in by (values nil_back [z] :: at_pr :: known) (holds (Nil, z)) end)
    (fn known =>
      let
        val at_l = by known (mp_property l)
        val (cp, cx, cz) = (V p, V x, V z)
        fun mp (c, d) th th' = by (values at_l [term c, term d] :: formula known c :: formula known d :: th :: th' :: known) (holds (l, term d))
        val one = from_cons (p, l, To (x, z)) (formula known (T (cx, cz)) :: known)
        val two = from_cons (p, l, x) known
        val frege = by_theorem known l (T (T (cp, T (cx, cz)), T (T (cp, cx), T (cp, cz)))) (#frege (pr_logic known) (cp, cx, cz))
        val th = mp (T (cp, cx), T (cp, cz)) two (mp (T (cp, T (cx, cz)), T (T (cp, cx), T (cp, cz))) one frege)
      in to_cons (p, l, z) known th end)
  fun mp known l (c, d) th th' =
    by (values mp_holds [l, term c, term d] :: formula known c :: formula known d :: th :: th' :: known) (holds (l, term d))

  (* ---- induction over pairs (l, x) of sets ---- *)
  val (kl, ks, kt) = (v "k.l", v "k.s", v "k.t")
  fun of_pair body z = Forall ("k.s", Forall ("k.t", chain [Set ks, Set kt, Equal (z, Ordered (ks, kt))] (body (ks, kt))))
  (* th: body (s, t). known: s and t are sets *)
  fun to_pair body (s, t) known th =
    let
      val hyps = [Set ks, Set kt, Equal (Ordered (s, t), Ordered (ks, kt))]
      val equal = by (pair_parts (s, t) (ks, kt) :: List.map assume hyps @ known) (And (Equal (s, ks), Equal (t, kt)))
    in close ["k.s", "k.t"] (given hyps (Q.replace [and_left equal, and_right equal] th (body (ks, kt)))) end
  fun from_pair body (s, t) known =
    let val h = by known (of_pair body (Ordered (s, t)))
    in by (values h [s, t] :: Q.reflexive (Ordered (s, t)) :: sets_of [s, t] @ known) (body (s, t)) end
  fun over_pairs relation clauses body steps =
    let val goals = #goals relation ("z", of_pair body (v "z"))
    in #induction relation ("z", of_pair body (v "z")) (ListPair.mapEq (fn (goal, step) => prove goal step) (goals, steps)) end

  (* ---- the assumptions of the list ---- *)
  fun occurring (x, l) = And (In (x, f), And (In (l, ls), holds (l, x)))
  val occurring_pairs = over_pairs occurs (occurs_clauses (f, ls)) occurring
    [fn known =>
       let val th = by_theorem known l (T (V p, V p)) (#identity (pr_logic known) (V p))
           val th = to_cons (p, l, p) known th
           val here = cons_list (p, l) :: known
       in to_pair occurring (p, Cons (p, l)) (code_set 6 [p, l] :: sets_of [p, l] @ known) (by (th :: here) (occurring (p, Cons (p, l)))) end,
     fn known =>
       let val h = from_pair occurring (p, l) known
           val more = h :: known
           val th = mp more l (V p, T (V q, V p)) (by [h] (holds (l, p)))
                      (by_theorem more l (T (V p, T (V q, V p))) (#weakening (pr_logic more) (V p, V q)))
           val th = to_cons (q, l, p) known th
           val here = cons_list (q, l) :: known
       in to_pair occurring (p, Cons (q, l)) (code_set 6 [q, l] :: sets_of [p, q, l] @ known) (by (th :: here) (occurring (p, Cons (q, l)))) end]
  (* x, l: if x occurs in the list l, then (l, x) holds *)
  fun assumption_holds known (x, l) =
    let val h = by known (In (Ordered (x, l), oc))
    in by [from_pair occurring (x, l) (use h (values occurring_pairs [Ordered (x, l)]) :: known)] (holds (l, x)) end
  val first_occurs = List.nth (#closed occurs, 0)
  val later_occurs = List.nth (#closed occurs, 1)
  (* x, p, l: sets for the pair (x, cons (p, l)) *)
  fun occurs_sets (x, p, l) = pair_set (x, Cons (p, l)) :: code_set 6 [p, l] :: sets_of [x, p, l]
  fun is_first known (p, l) = by (values first_occurs [p, l] :: occurs_sets (p, p, l) @ known) (In (Ordered (p, Cons (p, l)), oc))

  (* ---- generalisation: x is generalised for i, if i is free in no formula of the list ---- *)
  fun general_property l =
    Forall ("k.x", Forall ("k.z", chain [In (z, w), formula_in x, free_in_none (f, oc, nf) (z, l), holds (l, x)] (holds (l, All (z, x)))))
  val sx = v "seq.x"
  (* from known, which has a theorem all: "p (seq.x) for each formula seq.x in cons (p, l)": the same for l *)
  fun for_tail known all goal (p, l) =
    let
      val hyps = [formula_in sx, In (Ordered (sx, l), oc)]
      val more = List.map assume hyps @ known
      val there = by (values later_occurs [sx, p, l] :: use (List.nth (more, 1)) (values occurring_pairs [Ordered (sx, l)]) ::
                      occurs_sets (sx, p, l) @ more) (In (Ordered (sx, Cons (p, l)), oc))
    in generalisation "seq.x" (given hyps (by (there :: values all [sx] :: more) goal)) end
  fun for_head known all goal (p, l) = by (values all [p] :: is_first known (p, l) :: known) goal
  val general_holds = over_lists general_property
    (fn known =>
      let val at_pr = by (values nil_there [x] :: known) (In (x, pr))
          val more = at_pr :: known
          val th = #rule (pr_logic more) 7 [z, x] (A (z, V x)) more
      in by (values nil_back [All (z, x)] :: formula known (A (z, V x)) :: th :: known) (holds (Nil, All (z, x))) end)
    (fn known =>
      let
        val at_l = by known (general_property l)
        val none = by known (free_in_none (f, oc, nf) (z, Cons (p, l)))
        val head = for_head known none (In (Ordered (z, p), nf)) (p, l)
        val tail = for_tail known none (In (Ordered (z, sx), nf)) (p, l)
        val (cp, cx) = (V p, V x)
        val c = formula known (T (cp, cx))
        val one = from_cons (p, l, x) known
        val all = by (values at_l [To (p, x), z] :: tail :: c :: one :: known) (holds (l, All (z, To (p, x))))
        val moved = T (A (z, T (cp, cx)), T (cp, A (z, cx)))
        val moving = by_theorem known l moved (#rule (pr_logic known) 6 [z, p, x] moved (head :: known))
        val th = mp known l (A (z, T (cp, cx)), T (cp, A (z, cx))) all moving
      in to_cons (p, l, All (z, x)) (formula known (A (z, cx)) :: known) th end)

  (* ---- from the list l to a list m with the same formulas and perhaps more ---- *)
  fun larger_property l = Forall ("k.l", Forall ("k.x", chain [In (kl, ls), formula_in x, contained (f, oc) (l, kl), holds (l, x)] (holds (kl, x))))
  val larger_holds = over_lists larger_property
    (fn known => by_theorem known kl (V x) (by (values nil_there [x] :: known) (In (x, pr))))
    (fn known =>
      let
        val at_l = by known (larger_property l)
        val all = by known (contained (f, oc) (Cons (p, l), kl))
        val head = for_head known all (In (Ordered (p, kl), oc)) (p, l)
        val tail = for_tail known all (In (Ordered (sx, kl), oc)) (p, l)
        val one = from_cons (p, l, x) known
        val two = by (values at_l [kl, To (p, x)] :: tail :: formula known (T (V p, V x)) :: one :: known) (holds (kl, To (p, x)))
      in mp known kl (V p, V x) (assumption_holds (head :: known) (p, kl)) two end)

  (* ---- induction over the proofs of Stage01 ---- *)
  fun correct (l, x) = And (In (l, ls), And (In (x, f), holds (l, x)))
  val sequent_clauses_here = sequent_clauses base (ls, oc, s)
  val stage01_v =
    let
      val (cp, cq, cr) = (V p, V q, V r)
      fun result (l, c) known th = to_pair correct (l, term c) (sets_of [l] @ formula_set known c @ known)
                                     (by (th :: formula known c :: known) (correct (l, term c)))
      and formula_set known c = [set_of (formula known c), by (sets_of [l, m] @ known) (Set l)]
      (* the axiom with number n in proof_clauses *)
      fun axiom n ts c known = result (l, c) known (by_theorem known l c (#rule (pr_logic known) n ts c known))
      fun there t known = let val h = from_pair correct t known in h end
    in over_pairs sequents sequent_clauses_here correct
      [axiom 0 [p] cp, axiom 1 [p, q] (T (cp, T (cq, cp))), axiom 2 [p, q, r] (T (T (cp, T (cq, cr)), T (T (cp, cq), T (cp, cr)))),
       axiom 3 [p] (T (T (T (cp, B), B), cp)), axiom 5 [i, j, p, q] (T (A (i, cp), cq)),
       axiom 6 [i, p, q] (T (A (i, T (cp, cq)), T (cp, A (i, cq)))),
       fn known => result (l, cp) known (assumption_holds known (p, l)),
       fn known =>
         let val more = there (l, p) known :: from_pair correct (l, To (p, q)) (set_of (formula known (T (cp, cq))) :: known) :: known
         in result (l, cq) known (mp more l (cp, cq) (by more (holds (l, p))) (by more (holds (l, To (p, q))))) end,
       fn known =>
         let val more = there (l, p) known :: known
         in result (l, A (i, cp)) known (by (values general_holds [l, p, i] :: more) (holds (l, All (i, p)))) end,
       fn known =>
         let val more = from_pair correct (Cons (p, l), q) (code_set 6 [p, l] :: sets_of [p, l] @ known) :: known
         in result (l, T (cp, cq)) known (from_cons (p, l, q) more) end,
       fn known =>
         let val more = there (l, p) known :: known
             val th = by (values larger_holds [l, m, p] :: more) (holds (m, p))
         in to_pair correct (m, p) (sets_of [m, p] @ known) (by (th :: known) (correct (m, p))) end]
    end
  val proved_v =
    let
      val hyps = [Set l, Set x, In (Ordered (l, x), sq)]
      val known = List.map assume hyps
      val th = from_pair correct (l, x) (use (List.nth (known, 2)) (values stage01_v [Ordered (l, x)]) :: known)
    in given hyps th end

  (* ---- there is a translation ---- *)
  fun translation (l, x) = Exists ("k.y", And (formula_in y, In (Triple (l, x, y), im)))
  val exists_v = over_lists (fn l => Forall ("k.x", Implies (formula_in x, translation (l, x))))
    (fn known => witness (x, "k.y", And (formula_in y, In (Triple (Nil, x, y), im)))
      (by (values (List.nth (#closed implication, 0)) [x] :: code_set 5 [] :: triple_set (Nil, x, x) @ sets_of [x] @ known)
        (And (formula_in x, In (Triple (Nil, x, x), im)))))
    (fn known =>
      let val at_l = by known (Forall ("k.x", Implies (formula_in x, translation (l, x))))
          val some = use (formula known (T (V p, V x))) (values at_l [To (p, x)])
          val some = is (translation (l, To (p, x))) some
      in take "k.u" some (fn h =>
        let val u = v "k.u"
            val more = h :: known
        in witness (u, "k.y", And (formula_in y, In (Triple (Cons (p, l), x, y), im)))
             (by (values (List.nth (#closed implication, 1)) [p, l, x, u] :: code_set 6 [p, l] :: triple_set (Cons (p, l), x, u) @
                  sets_of [p, l, x, u] @ more) (And (formula_in u, In (Triple (Cons (p, l), x, u), im)))) end) end)

  (* ---- the classes for the variables: one after the other, first those whose definitions use the others. So each class is put
     in while the classes in it are still variables, and the terms stay small ---- *)
  fun without [] th = th
    | without (h :: hs) th = (case statement th of Implies (p, _) => without hs (use (is p h) th) | _ => raise Fail "without")
  fun with_class (c, class, clauses, facts) th =
    without facts (values (generalisation c (given (Clauses.hypotheses (v c) clauses) th)) [class])
  val classes = List.map (fn (c, class, clauses) => (c, class, clauses, I.defined class clauses)) [("sq", Sequents base (ls, oc, s), sequent_clauses_here), ("pr", Proofs base (s, w), proof_clauses base (s, w)),
    ("im", Implication (f, ls), implication_clauses (f, ls)), ("oc", Occurs (f, ls), occurs_clauses (f, ls)), ("ls", Lists f, list_clauses f)]
  (* the other classes occur in no assumption but formula_rules, all_rule *)
  fun for_classes ws th =
    let
      val th = List.foldl (fn (c, th) => with_class c th) th classes
      val th = values (close ["f", "nf", "ff", "su"] (given (formula_rules @ [all_rule]) th))
                 [QFormulas w, NotFree w, FreeFor (w, QFormulas w, NotFree w), Substitution (w, QFormulas w)]
    in close ws (without (List.map (all_elim w) QT.formula_facts) th) end
  val implication_exists = for_classes ["w"] exists_v
  val stage01_to_stage00 = for_classes ["w", "s", "l", "k.x"] proved_v
  val nothing_new = for_classes ["w", "s", "k.x"]
    (let val hyps = [Set x, In (Ordered (Nil, x), sq)]
         val known = List.map assume hyps
         val th = values (close ["l", "k.x"] proved_v) [Nil, x]
         val th = by (th :: code_set 5 [] :: known) (correct (Nil, x))
     in given hyps (by [th, values nil_there [x]] (In (x, pr))) end)
end;
