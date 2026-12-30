(* theory_chain/SetTheory/translation.ML: the translation of coded formulas with class terms into formulas of Stage03: each formula
   and each term has exactly one. Load after atom_laws.ML. Untrusted: each step is made by S.

   The definition is that of ../Stage00/workshop/class_terms/logic.ML: (kind, (n, (x, y))) says that y is the translation of the
   expression x. For a term x, y says "the class n is x". For a formula, n is always n1. *)
structure TranslationNames =
struct
  local
    open Terms Names CodeNames QuantifierNames ExpressionNames ShapeNames
    val v = Variable
    val (a, b, i, m, p, q, r, s) = (v "a", v "b", v "i", v "m", v "p", v "q", v "r", v "s")
    val (n0, n1, n2) = (v "n0", v "n1", v "n2")
    fun four (k, n, x, y) = Ordered (k, Ordered (n, Ordered (x, y)))
    fun clause xs side premises result : Clauses.clause =
      {variables = xs, side = List.foldr And (Not False) (List.map (fn x => Set (v x)) xs @ side), premises = List.map four premises, result = four result}
  in
    (* n may be the name in the translation of a term *)
    fun New (u, w) n = And (In (n, w), And (Not (In (n, u)), Not (Equal (n, n0))))
    fun translation_clauses (u, w) =
      [clause [] [] [] (F, n1, Bottom, Bottom),
       clause ["a", "b", "r", "s"] [] [(T, n1, a, r), (T, n2, b, s)] (F, n1, Member (a, b), At (r, s)),
       clause ["p", "q", "r", "s"] [] [(F, n1, p, r), (F, n1, q, s)] (F, n1, To (p, q), To (r, s)),
       clause ["i", "p", "r"] [In (i, u)] [(F, n1, p, r)] (F, n1, All (i, p), All (i, r)),
       clause ["m", "i"] [New (u, w) m, In (i, u)] [] (T, m, i, Eq (m, i)),
       clause ["m", "i", "p", "r"] [New (u, w) m, In (i, u)] [(F, n1, p, r)] (T, m, Abstract (i, p), Is (m, i, r))]
  end
end;

functor Translation (structure Before : STAGE03 structure S : STAGE04 where type stage03 = Before.theorem
                     val definitions : Kernel.theorem list) =
struct
  structure A = AtomLaws (structure Before = Before structure S = S val definitions = definitions)
  structure E4 = Expressions4 (structure Before = Before structure S = S val definitions = definitions)
  structure Laws = A.Laws
  open Names CodeNames QuantifierNames SequentNames ReplacementNames LeibnizNames ExpressionNames ShapeNames TranslationNames
  open Terms S Laws.M.H.Tools.Rules Laws.M Laws.M.H Laws A.C A
  val (fo, te) = (ExpressionNames.F, ExpressionNames.T)    (* the two kinds *)
  val (u4, ex, nx, sx) = (E4.u, E4.ex, E4.nx, E4.sx)
  val (a, b, c, i, j, m, p, q, r, s, y, z) = (v "a", v "b", v "c", v "i", v "j", v "m", v "p", v "q", v "r", v "s", v "y", v "z")
  fun is_a kind x = In (Ordered (kind, x), ex)
  fun new n = New (u4, w) n
  val clauses = translation_clauses (u4, w)
  val translation = I.assumed (v "tx") clauses
  fun tx (k, n, x, y) = In (tuple [k, n, x, y], v "tx")

  (* ---- the variables of Stage04 are variables of Stage03, and n0, n1, n2, n3 are not among them ---- *)
  val part_of_w = assume (Forall ("k.x", Implies (In (v "k.x", u4), In (v "k.x", w))))
  val reserved = List.map (fn n => assume (Not (In (n, u4)))) names
  val user_law =
    let val h = In (i, u4)
        fun one n = let val e = Equal (n, i)
                        val th = discharge e (by [Q.replace [assume e] (assume h) (In (n, u4)), assume (Not (In (n, u4)))] False)
                        val e' = Equal (i, n)
                    in [th, discharge e' (by [th, Q.symmetric (assume e')] False)] end
        val ths = values part_of_w [i] :: List.concat (List.map one names) @ [assume h]
        val goal = List.foldr And (Not False) (user i)
    in close ["i"] (discharge h (by (set_from u4 i :: ths) goal)) end
  (* for each i in is, with (i in u4) known: what follows *)
  fun users is known = List.concat (List.map (fn i => [set_from u4 i, by (values user_law [i] :: known) (List.foldr And (Not False) (user i))]) is) @ known
  val name_sets = sets_of names @ fixed @ reserved
  fun clause_of n ts (k, n', x, y) known = E4.clause_of translation n ts [k, n', x, y] known
  val kinds_differ = E4.solve [] (fo, te, assume (Equal (fo, te)))
  val not_same = case kinds_differ of E4.Clash th => discharge (Equal (fo, te)) th | _ => raise Fail "kinds"
  val not_same' = discharge (Equal (te, fo)) (by [not_same, Q.symmetric (assume (Equal (te, fo)))] False)
  val kind_facts = [not_same, not_same', Q.reflexive fo, Q.reflexive te]
  (* new names differ from n1, n2 and so on only if this is known *)
  val new_facts = List.map (fn n => by (assume (Not (In (n, u4))) :: fixed) (new n)) [n1, n2, n3]

  (* ---- the arguments of the translation ---- *)
  (* x is an expression of the kind k, y is a formula of Stage03, and n is the name for the kind *)
  fun named (k, n) = Or (And (Equal (k, fo), Equal (n, n1)), And (Equal (k, te), new n))
  fun arguments ts = case ts of [k, n, x, y] => And (is_a k x, And (In (y, f), named (k, n))) | _ => raise Fail "translation"
  val about_arguments =
    let
      val body = arguments
      fun step premises is ((k, n, x, y), (number, ts)) formula_y known =
        let
          val known = users is (name_sets @ known)
          val known = List.map (fn (k, n, x, y) => from_tuple body [k, n, x, y] (E4.code_is_set known k :: known)) premises @ known
          val known = by (Q.reflexive n1 :: kind_facts @ known) (named (k, n)) :: formula_y known @ known
          val known = sets_of [y] @ known
          val e = by (E4.clause_of E4.expressions number ts [k, x] known :: known) (body [k, n, x, y])
        in to_tuple body [k, n, x, y] (List.map (E4.code_is_set known) [k, n, x, y]) e end
      fun fm c known = [formula known c]
    in over_tuples [a, b, c, i] translation body
      [step [] [] ((fo, n1, Bottom, Bottom), (0, [])) (fm B),
       step [(te, n1, a, r), (te, n2, b, s)] [] ((fo, n1, Member (a, b), At (r, s)), (1, [a, b])) (fn known => [values at_formula [r, s]]),
       step [(fo, n1, p, r), (fo, n1, q, s)] [] ((fo, n1, To (p, q), To (r, s)), (2, [p, q])) (fm (T (V r, V s))),
       step [(fo, n1, p, r)] [i] ((fo, n1, All (i, p), All (i, r)), (3, [i, p])) (fm (A (i, V r))),
       step [] [i] ((te, m, i, Eq (m, i)), (4, [i])) (fn known => [values eq_formula [m, i]]),
       step [(fo, n1, p, r)] [i] ((te, m, Abstract (i, p), Is (m, i, r)), (5, [i, p])) (fn known => [values class_formula [m, i, r]])] end
  (* known, and what follows from (k, n, x, y) in the translation, which is known *)
  fun learn (k, n, x, y) known =
    let val sets = List.map (E4.code_is_set known) [k, n, x, y]
        val h = by known (tx (k, n, x, y))
        val th = from_tuple arguments [k, n, x, y] (use h (values about_arguments [tuple [k, n, x, y]]) :: sets @ known)
        val name =
          if k = fo then by (th :: kind_facts) (Equal (n, n1)) else by (th :: kind_facts) (new n)
    in name :: th :: sets_of [y] @ known end

  (* ---- there is a translation: for a formula, and for a term with each name n that is allowed ---- *)
  val (ky, kn) = (v "k.y", v "k.m")
  fun some_y (k, n, x) = Exists ("k.y", And (Set ky, tx (k, n, x, ky)))
  fun for_kind k (one, two) = And (Implies (Equal (k, fo), one), Implies (Equal (k, te), two))
  fun every_name p = Forall ("k.m", Implies (new kn, p kn))
  fun only_formula known (one, two) th = by (th :: kind_facts) (for_kind fo (one, two))
  fun only_term known (one, two) th = by (th :: kind_facts) (for_kind te (one, two))
  fun exists_body ts = case ts of
      [k, x] => for_kind k (some_y (fo, n1, x), every_name (fn n => some_y (te, n, x))) | _ => raise Fail "exists"
  val exists_v =
    let
      fun one known x = by (from_tuple exists_body [fo, x] (E4.code_is_set known fo :: known) :: kind_facts) (some_y (fo, n1, x))
      fun two known n x =
        let val th = by (from_tuple exists_body [te, x] (E4.code_is_set known te :: known) :: kind_facts) (every_name (fn n => some_y (te, n, x)))
        in by (values th [n] :: new_facts @ known) (some_y (te, n, x)) end
      fun formula_step is x proof known =
        let val known = users is (name_sets @ known)
            fun result number ts y known = witness (y, "k.y", And (Set ky, tx (fo, n1, x, ky))) (and_intro (E4.code_is_set known y) (clause_of number ts (fo, n1, x, y) known))
            val th = proof known result
        in to_tuple exists_body [fo, x] (List.map (E4.code_is_set known) [fo, x])
             (only_formula known (some_y (fo, n1, x), every_name (fn n => some_y (te, n, x))) th) end
      fun term_step is x proof known =
        let val known = users is (name_sets @ known)
            val m_new = assume (new m)
            val here = m_new :: set_from w m :: known
            fun result number ts y known = witness (y, "k.y", And (Set ky, tx (te, m, x, ky))) (and_intro (E4.code_is_set known y) (clause_of number ts (te, m, x, y) known))
            val th = generalisation "k.m" (all_elim kn (generalisation "m" (discharge (new m) (proof here result))))
        in to_tuple exists_body [te, x] (List.map (E4.code_is_set known) [te, x])
             (only_term known (some_y (fo, n1, x), every_name (fn n => some_y (te, n, x))) th) end
      fun with_y name (k, n, x) c known proof = take name c (fn h => proof (learn (k, n, x, v name) (h :: known)))
      val (kr, ks) = (v "k.r", v "k.s")
      fun fml known t c = set_of (formula known c) :: known
    in over_tuples [a, b] E4.expressions exists_body
      [formula_step [] Bottom (fn known => fn result => result 0 [] Bottom known),
       formula_step [] (Member (a, b)) (fn known => fn result =>
         with_y "k.r" (te, n1, a) (two known n1 a) known (fn known => with_y "k.s" (te, n2, b) (two known n2 b) known (fn known =>
           result 1 [a, b, kr, ks] (At (kr, ks)) (sets_of [kr, ks, At (kr, ks)] @ values at_formula [kr, ks] :: known)))),
       formula_step [] (To (p, q)) (fn known => fn result =>
         with_y "k.r" (fo, n1, p) (one known p) known (fn known => with_y "k.s" (fo, n1, q) (one known q) known (fn known =>
           result 2 [p, q, kr, ks] (To (kr, ks)) known))),
       formula_step [i] (All (i, p)) (fn known => fn result =>
         with_y "k.r" (fo, n1, p) (one known p) known (fn known => result 3 [i, p, kr] (All (i, kr)) known)),
       term_step [i] i (fn known => fn result => result 4 [m, i] (Eq (m, i)) (sets_of [Eq (m, i)] @ values eq_formula [m, i] :: known)),
       term_step [i] (Abstract (i, p)) (fn known => fn result =>
         with_y "k.r" (fo, n1, p) (one known p) known (fn known =>
           result 5 [m, i, p, kr] (Is (m, i, kr)) (sets_of [Is (m, i, kr)] @ values class_formula [m, i, kr] :: known)))] end

  val arguments_law =
    let val ts = [a, b, c, y]
        val hyps = List.map Set ts @ [In (tuple ts, v "tx")]
        val known = List.map assume hyps
    in close ["a", "b", "c", "y"] (given hyps (from_tuple arguments ts (use (List.last known) (values about_arguments [tuple ts]) :: known))) end

  (* ---- there is only one ---- *)
  (* es: equations between the terms of a tuple and those of a clause, whose variables have the names x'. The formula p follows
     from the known formula p', which has the terms of the clause *)
  fun moved_back es known p' p = Q.replace (List.map Q.symmetric es) (by known p') p
  fun primed x = v (x ^ "'")
  val [a1, b1, p1, q1, r1, s1, i1] = List.map primed ["a", "b", "p", "q", "r", "s", "i"]
  val m1 = primed "m"
  (* the codes in the clauses with the variables x' are sets: this follows from the premises of each clause *)
  val clause_sets =
    let val made = [At (r1, s1), Eq (m1, i1), Is (m1, i1, r1)]
    in List.map (fn t => E4.code_is_set name_sets t) [fo, te] @
       List.map (values arguments_law) [[te, n1, a1, r1], [te, n2, b1, s1], [fo, n1, p1, r1], [fo, n1, q1, s1]] @
       [values at_formula [r1, s1], values eq_formula [m1, i1], values class_formula [m1, i1, r1], values user_law [i1]] @ sets_of made end
  fun invert_translation ts goal known proof = E4.invert translation clauses ts goal (clause_sets @ known) proof
  fun unique_body ts = case ts of [k, n, x, y] => Forall ("k.z", Implies (Set (v "k.z"), Implies (tx (k, n, x, v "k.z"), Equal (y, v "k.z")))) | _ => raise Fail "unique"
  val kz = v "k.z"
  val unique_v =
    let
      (* pairs: the premises (k, n, x, y) of the clause, with x and y for the second translation. result: what y is made of *)
      fun step number is (k, n, x, y) pairs own known =
        let
          val known = users is (name_sets @ known)
          val kz_set = assume (Set kz)
          val th = invert_translation [k, n, x, kz] (Equal (y, kz)) (kz_set :: known) (fn m => fn here => fn es =>
            if m = number then
              let
                fun one ((k, n, x, y), (x', y')) =
                  let val same = by (from_tuple unique_body [k, n, x, y] (E4.code_is_set known k :: known) :: []) (unique_body [k, n, x, y])
                      val moved = moved_back es here (tx (k, n, x', y')) (tx (k, n, x, y'))
                  in by (values same [y'] :: moved :: here) (Equal (y, y')) end
                val eqs = List.map one pairs
              (* kz is the code in the clause *)
                val (last, others) = List.partition (fn e => #1 (Q.sides e) = kz) es
              in Q.transitive (Q.equal (eqs @ others) (y, #2 (Q.sides (hd last)))) (Q.symmetric (hd last)) end
            else by [E4.class_or_variable (own here) es] (Equal (y, kz)))
        in to_tuple unique_body [k, n, x, y] (List.map (E4.code_is_set known) [k, n, x] @ [E4.code_is_set known y])
             (generalisation "k.z" (discharge (Set kz) th)) end
    in over_tuples [a, b, c, i] translation unique_body
      [step 0 [] (fo, n1, Bottom, Bottom) [] (fn h => h),
       fn known => step 1 [] (fo, n1, Member (a, b), At (r, s)) [((te, n1, a, r), (a1, r1)), ((te, n2, b, s), (b1, s1))] (fn h => h)
         (sets_of [At (r, s)] @ values at_formula [r, s] :: learn (te, n1, a, r) (learn (te, n2, b, s) (name_sets @ known))),
       step 2 [] (fo, n1, To (p, q), To (r, s)) [((fo, n1, p, r), (p1, r1)), ((fo, n1, q, s), (q1, s1))] (fn h => h),
       step 3 [i] (fo, n1, All (i, p), All (i, r)) [((fo, n1, p, r), (p1, r1))] (fn h => h),
       fn known => step 4 [i] (te, m, i, Eq (m, i)) [] (fn h => learn (fo, n1, p1, r1) (name_sets @ h))
         (sets_of [Eq (m, i)] @ values eq_formula [m, i] :: users [i] known),
       fn known =>
         let val known = learn (fo, n1, p, r) (users [i] (name_sets @ known))
         in step 5 [i] (te, m, Abstract (i, p), Is (m, i, r)) [((fo, n1, p, r), (p1, r1))] (fn h => h)
              (sets_of [Is (m, i, r)] @ values class_formula [m, i, r] :: known) end] end

  (* a variable that is not free in x is not free in its translation *)
  fun absent (i, k, x) = In (Triple (i, k, x), nx)
  val kc = v "k.c"
  fun absent_body ts = case ts of
      [k, n, x, y] => Forall ("k.c", Implies (In (kc, u4), Implies (absent (kc, k, x), nf_of (kc, y)))) | _ => raise Fail "absent"
  (* a variable of Stage04 is no new name *)
  val new_differs =
    let val hs = [new m, In (kc, u4)]
        fun one (s, t) = let val e = Equal (s, t)
          in discharge e (by [Q.replace [assume e] (assume (List.nth (hs, 1))) (In (m, u4)), assume (hd hs)] False) end
        val old = discharge (Equal (n0, m)) (by [Q.symmetric (assume (Equal (n0, m))), assume (hd hs)] False)
    in close ["m", "k.c"] (given hs (and_intro (one (m, kc)) (and_intro (one (kc, m)) old))) end
  val absent_v =
    let
      val j1 = primed "j"
      (* goal: kc is not free in y. The clauses of absent have the variables x' *)
      fun step is (t as (k, n, x, y)) premises more proof known =
        let
          val known = List.foldl (fn (t, known) => learn t known) (users is (name_sets @ known)) premises
          val known = sets_of [y] @ more @ known
          val hs = [In (kc, u4), absent (kc, k, x)]
          val known = users [kc] (assume (hd hs) :: known)
          val goal = nf_of (kc, y)
          val th = E4.invert E4.absent (absent_clauses (u4, ex)) [kc, k, x] goal known (proof goal)
        in to_tuple absent_body [k, n, x, y] (List.map (E4.code_is_set known) [k, n, x, y]) (generalisation "k.c" (discharge (hd hs) th)) end
      (* kc is not free in y, for a part x of the expression; x' is its name in the clause of absent *)
      fun part known es ((k, n, x, y), x') =
        let val there = moved_back es known (absent (i1, k, x')) (absent (kc, k, x))
            val h = from_tuple absent_body [k, n, x, y] (E4.code_is_set known k :: known)
        in by (values h [kc] :: there :: known) (nf_of (kc, y)) end
      (* the class term in one of the equations is a variable *)
      fun clash known es goal = by [E4.class_or_variable known es] goal
      val (pr, ar, bs, qs) = ((fo, n1, p, r), (te, n1, a, r), (te, n2, b, s), (fo, n1, q, s))
      fun way (s, t) = discharge (Equal (s, t)) (Q.symmetric (assume (Equal (s, t))))
    in over_tuples [a, b, c, i] translation absent_body
      [step [] (fo, n1, Bottom, Bottom) [] [] (fn goal => fn _ => fn known => fn _ => by (values nf_bottom [kc] :: known) goal),
       step [] (fo, n1, Member (a, b), At (r, s)) [ar, bs] [values at_formula [r, s]] (fn goal => fn _ => fn known => fn es =>
         by (values at_free [r, s, kc] :: part known es (ar, a1) :: part known es (bs, b1) :: known) goal),
       step [] (fo, n1, To (p, q), To (r, s)) [pr, qs] [] (fn goal => fn _ => fn known => fn es =>
         by (values nf_to [kc, r, s] :: part known es (pr, p1) :: part known es (qs, q1) :: known) goal),
       step [i] (fo, n1, All (i, p), All (i, r)) [pr] [] (fn goal => fn n => fn known => fn es =>
         if n = 3 then Q.replace [Q.transitive (Q.equal es (kc, i1)) (Q.equal es (i1, i))] (by (values nf_bound [i, r] :: known) (nf_of (i, All (i, r)))) goal
         else by (values not_free_all [kc, i, r] :: part known es (pr, p1) :: known) goal),
       step [i] (te, m, i, Eq (m, i)) [] [values eq_formula [m, i]] (fn goal => fn n => fn known => fn es =>
         if n = 5 then
           let val th = moved_back es known (differ (j1, i1)) (differ (i, kc))
           in by (values eq_free [m, i, kc] :: th :: way (kc, i) :: values new_differs [m, kc] :: known) goal end
         else clash (if n = 7 then E4.absent_to_expression known (i1, fo, p1) :: known else known) es goal),
       step [i] (te, m, Abstract (i, p), Is (m, i, r)) [pr] [values class_formula [m, i, r]] (fn goal => fn n => fn known => fn es =>
         let val free = values class_free [m, i, r, kc] :: values new_differs [m, kc] :: known
         in if n = 5 then clash known es goal
            else if n = 6 then by (Q.transitive (Q.equal es (kc, i1)) (Q.equal es (i1, i)) :: free) goal
            else by (part known es (pr, p1) :: way (i, kc) :: free) goal end)] end

  (* n1, n2 and n3 are not free in the translation y of a formula. In that of a term with the name n: only n may be free *)
  fun new_body ts = case ts of
      [k, n, x, y] => let fun one c = Implies (Or (Equal (k, fo), differ (c, n)), nf_of (c, y)) in And (one n1, And (one n2, one n3)) end
    | _ => raise Fail "new names"
  fun implied p proof = discharge p (proof (assume p))
  val new_names_v =
    let
      val (pr, ar, bs, qs) = ((fo, n1, p, r), (te, n1, a, r), (te, n2, b, s), (fo, n1, q, s))
      fun step is (t as (k, n, x, y)) premises more proof known =
        let
          val known = List.foldl (fn (t, known) => learn t known) (users is (name_sets @ known)) premises
          fun inner (k, n, x, y) = from_tuple new_body [k, n, x, y] (E4.code_is_set known k :: known)
          val known = List.map inner premises @ sets_of [y] @ more @ kind_facts @ known
          fun one c = implied (Or (Equal (k, fo), differ (c, n))) (fn h => by (proof c (h :: known) @ h :: known) (nf_of (c, y)))
        in to_tuple new_body [k, n, x, y] (List.map (E4.code_is_set known) [k, n, x, y]) (and_intro (one n1) (and_intro (one n2) (one n3))) end
      fun other c m = implied (Equal (m, c)) (fn e => Q.symmetric e)
    in over_tuples [a, b, c, i] translation new_body
      [step [] (fo, n1, Bottom, Bottom) [] [] (fn c => fn _ => [values nf_bottom [c]]),
       step [] (fo, n1, Member (a, b), At (r, s)) [ar, bs] [values at_formula [r, s]] (fn c => fn _ =>
         [if c = n1 then values at_bound [r, s] else if c = n2 then values at_bound2 [r, s] else values at_free [r, s, c]]),
       step [] (fo, n1, To (p, q), To (r, s)) [pr, qs] [] (fn c => fn _ => [values nf_to [c, r, s]]),
       step [i] (fo, n1, All (i, p), All (i, r)) [pr] [] (fn c => fn _ => [values not_free_all [c, i, r]]),
       step [i] (te, m, i, Eq (m, i)) [] [values eq_formula [m, i]] (fn c => fn _ => [values eq_free [m, i, c], values new_differs [m, i]]),
       step [i] (te, m, Abstract (i, p), Is (m, i, r)) [pr] [values class_formula [m, i, r]] (fn c => fn _ => [values class_free [m, i, r, c], other c m])] end
  (* what follows from (k, n, x, y) in the translation, for the names n1, n2, n3 *)
  fun learn_new (k, n, x, y) known =
    let val sets = List.map (E4.code_is_set known) [k, n, x, y]
    in from_tuple new_body [k, n, x, y] (use (by known (tx (k, n, x, y))) (values new_names_v [tuple [k, n, x, y]]) :: sets @ known) :: known end

  (* ---- each term s has a translation e for the name n3; there is such a class n3; and from e follows for each other name n:
          (n = n3) exactly if n is s ---- *)
  val ke = v "k.e"
  fun names_for (x, e) = Forall ("k.m", Implies (new kn, Implies (differ (kn, n3),
    Exists ("k.y", And (Set ky, And (tx (te, kn, x, ky), two_ways (Cons (e, Nil)) (Eq (kn, n3), ky)))))))
  fun described (x, e) = And (Set e, And (tx (te, n3, x, e), And (proves Nil (Some (n3, e)), names_for (x, e))))
  fun term_body ts = case ts of [k, x] => Implies (Equal (k, te), Exists ("k.e", described (x, ke))) | _ => raise Fail "described"
  val described_v =
    let
      fun no_term x known =
        to_tuple term_body [fo, x] (List.map (E4.code_is_set known) [fo, x])
          (implied (Equal (fo, te)) (fn h => by (h :: kind_facts) (Exists ("k.e", described (x, ke)))))
      (* made n: the translation for the name n, and why *)
      fun term x made exists same known =
        let
          val m_new = assume (new kn)
          val m_other = assume (differ (kn, n3))
          val here = m_new :: m_other :: set_from w kn :: values new_differs [kn, i] :: implied (Equal (n3, kn)) Q.symmetric :: known
          val (y, y_set, y_in) = made kn here
          val th = witness (y, "k.y", And (Set ky, And (tx (te, kn, x, ky), two_ways (Cons (#1 (made n3 known), Nil)) (Eq (kn, n3), ky))))
            (and_intro y_set (and_intro y_in (same here)))
          val th = generalisation "k.m" (discharge (new kn) (discharge (differ (kn, n3)) th))
          val (e, e_set, e_in) = made n3 (new_facts @ known)
        in to_tuple term_body [te, x] (List.map (E4.code_is_set known) [te, x])
             (discharge (Equal (te, te)) (witness (e, "k.e", described (x, ke)) (and_intro e_set (and_intro e_in (and_intro (exists known) th))))) end
      fun y_of number ts (n, x, y) more known =
        let val known = sets_of [y] @ more @ known in (y, by known (Set y), clause_of number ts (te, n, x, y) known) end
    in over_tuples [a, b] E4.expressions term_body
      [no_term Bottom, no_term (Member (a, b)), no_term (To (p, q)), no_term (All (i, p)),
       fn known =>
         let val known = users [i] (name_sets @ known)
         in term i (fn n => y_of 4 [n, i] (n, i, Eq (n, i)) [values eq_formula [n, i]])
              (fn known => by (values eq_exists [n3, i] :: known) (proves Nil (Some (n3, Eq (n3, i)))))
              (fn known => by (values eq_named [kn, n3, i] :: known) (two_ways (Cons (Eq (n3, i), Nil)) (Eq (kn, n3), Eq (kn, i)))) known end,
       fn known =>
         let
           val known = users [i] (name_sets @ known)
           val some = use (by known (is_a fo p)) (values exists_v [Ordered (fo, p)])
           val some = by (from_tuple exists_body [fo, p] (some :: E4.code_is_set known fo :: known) :: kind_facts) (some_y (fo, n1, p))
           val kr = v "k.r"
         in take "k.r" some (fn h =>
              let val known = learn_new (fo, n1, p, kr) (learn (fo, n1, p, kr) (h :: known))
              in term (Abstract (i, p)) (fn n => y_of 5 [n, i, p, kr] (n, Abstract (i, p), Is (n, i, kr)) [values class_formula [n, i, kr]])
                   (fn known => by (values class_exists [n3, i, kr] :: kind_facts @ known) (proves Nil (Some (n3, Is (n3, i, kr)))))
                   (fn known => by (values class_named [kn, n3, i, kr] :: known) (two_ways (Cons (Is (n3, i, kr), Nil)) (Eq (kn, n3), Is (kn, i, kr)))) known end) end] end

  (* ---- x2 is x with the term s for i. From e, "n3 is s", follows (w iff z), where y and z are the translations of x and x2, and
          w is y with n3 for i ---- *)
  val [kz1, kw1] = [v "k.z", v "k.w"]
  fun goal_body (k, n, x, x2, i, e) (y, z, w) =
    And (Set y, And (Set z, And (tx (k, n, x, y), And (tx (k, n, x2, z), And (In (w, f), And (put (n3, i) (y, w), two_ways (Cons (e, Nil)) (w, z)))))))
  fun goal_for t = Exists ("k.y", Exists ("k.z", Exists ("k.w", goal_body t (ky, kz1, kw1))))
  fun put_body ts = case ts of
      [s, i, k, x, x2] => Forall ("k.e", Implies (described (s, ke), for_kind k (goal_for (fo, n1, x, x2, i, ke),
        Forall ("k.m", Implies (new kn, Implies (differ (kn, n3), goal_for (te, kn, x, x2, i, ke)))))))
    | _ => raise Fail "translated put"
  fun give t (y, z, w) th =
    let val (y', z', w') = (ky, kz1, kw1)
    in witness (y, "k.y", Exists ("k.z", Exists ("k.w", goal_body t (y', z', w'))))
         (witness (z, "k.z", Exists ("k.w", goal_body t (y, z', w'))) (witness (w, "k.w", goal_body t (y, z, w')) th)) end
  fun take_three name c proof =
    take ("k.y" ^ name) c (fn h => take ("k.z" ^ name) h (fn h => take ("k.w" ^ name) h (proof (v ("k.y" ^ name), v ("k.z" ^ name), v ("k.w" ^ name)))))
  val translated_put_v =
    let
      val list = Cons (ke, Nil)
      (* what is known about s and e *)
      fun start known =
        let val known = users [i] (assume (described (s, ke)) :: E4.code_is_set name_sets te :: name_sets @ known)
            val known = learn_new (te, n3, s, ke) (learn (te, n3, s, ke) known)
            fun not_in n = values none_free [n, ke]
        in values one_list [ke] :: not_in n1 :: not_in n2 :: known end
      (* j is not free in e, since it is not free in s *)
      fun captured known j = 
        let val th = use (by known (tx (te, n3, s, ke))) (values absent_v [tuple [te, n3, s, ke]])
        in by (values (from_tuple absent_body [te, n3, s, ke] (th :: known)) [j] :: known) (nf_of (j, ke)) end
      fun result known t (y, z, w) more = give t (y, z, w) (by (more @ sets_of [y, z, w] @ known) (goal_body t (y, z, w)))
      fun use_put known (k, n, x, x2) name proof =
        let
          val h = by (values (from_tuple put_body [s, i, k, x, x2] (E4.code_is_set known k :: known)) [ke] :: kind_facts @ known)
                    (if k = fo then goal_for (fo, n1, x, x2, i, ke) else Forall ("k.m", Implies (new kn, Implies (differ (kn, n3), goal_for (te, kn, x, x2, i, ke)))))
          val h = if k = fo then h else by (values h [n] :: new_facts @ known) (goal_for (k, n, x, x2, i, ke))
        in take_three name h (fn (y, z, w) => fn h =>
             let val known = h :: sets_of [w] @ known
             in proof ((y, z, w), learn (k, n, x, y) (learn (k, n, x2, z) known)) end) end
      fun done (k, x, x2) known th =
        to_tuple put_body [s, i, k, x, x2] (List.map (E4.code_is_set known) [s, i, k, x, x2]) (generalisation "k.e" (discharge (described (s, ke)) th))
      fun no_kind other = implied other (fn h => h)
      fun formula_step (x, x2) proof known =
        let val known = start known
            val t = (fo, n1, x, x2, i, ke)
            val th = proof t known
        in done (fo, x, x2) known (by (th :: kind_facts) (for_kind fo (goal_for t, Forall ("k.m", Implies (new kn, Implies (differ (kn, n3), goal_for (te, kn, x, x2, i, ke))))))) end
      fun name_step (x, x2) proof known =                  (* for each name kn *)
        let val t = (te, kn, x, x2, i, ke)
            val more = [assume (new kn), assume (differ (kn, n3)), set_from w kn, values new_differs [kn, i], implied (Equal (n3, kn)) Q.symmetric]
        in generalisation "k.m" (discharge (new kn) (discharge (differ (kn, n3)) (proof t (more @ known)))) end
      fun term_step (x, x2) proof known =
        let val known = start known
            val th = name_step (x, x2) proof known
        in done (te, x, x2) known (by (th :: kind_facts) (for_kind te (goal_for (fo, n1, x, x2, i, ke), statement th))) end
      fun clause_y number ts t known = E4.clause_of translation number ts t known
      (* x does not change *)
      fun unchanged known =
        let
          val known = start known
          val about = E4.absent_to_expression known (i, k, p)
          fun same (kind, n) known =                       (* (k = kind) is known *)
            let
              val k_is = by known (Equal (k, kind))
              val there = Q.replace [k_is] (by known (absent (i, k, p))) (absent (i, kind, p))
              val here = Q.replace [k_is] about (is_a kind p)
              val known = here :: E4.code_is_set known kind :: known
              val all = from_tuple exists_body [kind, p] (use here (values exists_v [Ordered (kind, p)]) :: known)
              val some = by ((if kind = fo then all else values (by (all :: kind_facts) (every_name (fn n => some_y (te, n, p)))) [n]) :: kind_facts @ known) (some_y (kind, n, p))
              val y = v "k.y1"
            in take "k.y1" some (fn h =>
                 let val known = learn (kind, n, p, y) (h :: known)
                     val th = use (by known (tx (kind, n, p, y))) (values absent_v [tuple [kind, n, p, y]])
                     val free = by (values (from_tuple absent_body [kind, n, p, y] (th :: known)) [i] :: there :: known) (nf_of (i, y))
                     val known = free :: known
                 in result known (kind, n, p, p, i, ke) (y, y, y) [values put_unchanged [n3, i, y], values same_itself [list, y]] end) end
          val one = implied (Equal (k, fo)) (fn h => same (fo, n1) (h :: known))
          val two = implied (Equal (k, te)) (fn h => name_step (p, p) (fn _ => fn known => same (te, kn) known) (h :: known))
        in done (k, p, p) known (and_intro one two) end
    in over_tuples [a, b, c, i, j] E4.put put_body
      [unchanged,
       term_step (i, s) (fn t => fn known =>
         let
           val (y, w) = (Eq (kn, i), Eq (kn, n3))
           val known = sets_of [y, w] @ values eq_formula [kn, i] :: values eq_formula [kn, n3] :: known
           val names = values (by known (names_for (s, ke))) [kn]
           val z = v "k.z1"
         in take "k.z1" (by (names :: known) (Exists ("k.y", And (Set ky, And (tx (te, kn, s, ky), two_ways list (Eq (kn, n3), ky)))))) (fn h =>
              let val known = h :: known
              in result (learn (te, kn, s, z) known) t (y, z, w) [clause_y 4 [kn, i] [te, kn, i, y] known, values eq_put_right [n3, kn, i]] end) end),
       formula_step (Member (a, b), Member (a1, b1)) (fn t => fn known =>
         use_put known (te, n1, a, a1) "1" (fn ((y, z, u), known) => use_put known (te, n2, b, b1) "2" (fn ((y', z', u'), known) =>
           let val (ay, az, au) = (At (y, y'), At (z, z'), At (u, u'))
               val known = sets_of [ay, az, au] @ values at_formula [y, y'] :: values at_formula [z, z'] :: values at_formula [u, u'] :: known
           in result known t (ay, az, au) [clause_y 1 [a, b, y, y'] [fo, n1, Member (a, b), ay] known, clause_y 1 [a1, b1, z, z'] [fo, n1, Member (a1, b1), az] known,
                values at_put [n3, i, y, u, y', u'], values at_ways [list, u, z, u', z']] end))),
       formula_step (To (p, q), To (p1, q1)) (fn t => fn known =>
         use_put known (fo, n1, p, p1) "1" (fn ((y, z, u), known) => use_put known (fo, n1, q, q1) "2" (fn ((y', z', u'), known) =>
           let val made = (To (y, y'), To (z, z'), To (u, u'))
           in result known t made [formula known (T (V u, V u')), E4.code_is_set known (#1 made), E4.code_is_set known (#2 made),
                clause_y 2 [p, q, y, y'] [fo, n1, To (p, q), #1 made] known, clause_y 2 [p1, q1, z, z'] [fo, n1, To (p1, q1), #2 made] known,
                values put_to [n3, i, y, y', u, u'], values same_to [list, u, u', z, z']] end))),
       formula_step (All (j, p), All (j, p1)) (fn t => fn known =>
         let val known = users [j] known val known = values none_free [j, ke] :: captured known j :: known
         in use_put known (fo, n1, p, p1) "1" (fn ((y, z, u), known) =>
           let val made = (All (j, y), All (j, z), All (j, u))
           in result known t made [formula known (A (j, V u)), E4.code_is_set known (#1 made), E4.code_is_set known (#2 made),
                clause_y 3 [j, p, y] [fo, n1, All (j, p), #1 made] known, clause_y 3 [j, p1, z] [fo, n1, All (j, p1), #2 made] known,
                values put_all [n3, i, j, y, u], values same_all [list, j, u, z]] end) end),
       term_step (Abstract (j, p), Abstract (j, p1)) (fn t => fn known =>
         let val known = users [j] known val known = values none_free [j, ke] :: captured known j :: known
         in use_put known (fo, n1, p, p1) "1" (fn ((y, z, u), known) =>
           let val made = (Is (kn, j, y), Is (kn, j, z), Is (kn, j, u))
               val known = List.map (fn x => values class_formula [kn, j, x]) [y, z, u] @ sets_of [#1 made, #2 made, #3 made] @ known
           in result known t made [clause_y 5 [kn, j, p, y] [te, kn, Abstract (j, p), #1 made] known, clause_y 5 [kn, j, p1, z] [te, kn, Abstract (j, p1), #2 made] known,
                values class_put [n3, i, kn, j, y, u], values class_same [list, kn, j, u, z]] end) end)] end
end;
