(* theory_chain/SetTheory/atom_laws.ML: laws of the coded Stage01 about the translation of (s in t), where s and t may be class
   terms. Load after class_laws.ML. Untrusted: each step is made by S.

   ../Stage00/workshop/class_terms/logic.ML describes the translation. n0, n1, n2, n3 are variables that Stage04 does not have.
   The formulas of the translation have very large codes. So there is a class for each kind of formula, which gives the code for
   its parts: for example (n, i) in the class fe gives the code of (n = i). The laws below are about variables for these classes. *)
structure ShapeNames =
struct
  local
    open Terms Names Symbols CodeNames QuantifierNames LeibnizNames ExpressionNames
    val v = Variable
    val (n0, n1, n2) = (v "n0", v "n1", v "n2")
    val value = symbol "value" ["F", "a"] (Class ("x", In (Ordered (v "a", v "x"), v "F")))
    fun tuple [t] = t | tuple (t :: ts) = Ordered (t, tuple ts) | tuple [] = raise Fail "tuple"
    fun code f ts = value [f, tuple ts]
    fun shape f xs t = List.foldr Forall (List.foldr Implies (Equal (code f (List.map v xs), t)) (List.map (Set o v) xs)) xs
    val (n, i, k, p, q, x) = (v "k.n", v "k.i", v "k.k", v "k.p", v "k.q", v "k.x")
  in
    val value_for = code                                   (* the class, and the list of its arguments *)
    val classes = ["fe", "fs", "fc", "fi", "fa"]
    val [fe, fs, fc, fi, fa] = List.map v classes
    fun Eq (n, i) = code fe [n, i]                         (* (n = i) *)
    fun IsS (k, i) = code fs [k, i]                        (* i is a set, with the bound variable k *)
    fun Is (n, i, p) = code fc [n, i, p]                   (* the class n is {i | p} *)
    fun Im (x, q) = code fi [x, q]                         (* there is n2 with q, and (x in n2) *)
    fun At (p, q) = code fa [p, q]                         (* there is n1 with p, and Im (n1, q) *)
    (* the name of the class, its arguments, and the code for them *)
    val shapes =
      [("fa", ["k.p", "k.q"], Some (n1, Conj (p, Im (n1, q)))),
       ("fi", ["k.x", "k.q"], Some (n2, Conj (q, Member (x, n2)))),
       ("fc", ["k.n", "k.i", "k.p"], All (i, Both (Member (i, n), Conj (IsS (n0, i), p)))),
       ("fs", ["k.k", "k.i"], Some (k, Member (i, k))),
       ("fe", ["k.n", "k.i"], Same n0 (n, i))]
    val shape_laws = List.map (fn (f, xs, t) => shape (v f) xs t) shapes
    (* the scheme of comprehension: Stage01 proves that there is a class n that is {i | p}. s is "i is a set", c is "n is {i | p}":
       with their codes in place of these variables, the statement would be a very large term *)
    fun comprehension (w, f, nf, sq) =
      let val (s, c) = (v "k.s", v "k.c")
      in List.foldr Forall (List.foldr Implies (In (Ordered (Nil, Some (n, c)), sq))
           [In (n, w), In (i, w), In (k, w), Not (Equal (n, i)), Not (Equal (k, i)), In (p, f), In (Ordered (n, p), nf),
            Equal (s, Some (k, Member (i, k))), Equal (c, All (i, Both (Member (i, n), Conj (s, p))))])
           ["k.n", "k.i", "k.k", "k.p", "k.s", "k.c"] end
  end
end;

functor AtomLaws (structure Before : STAGE03 structure S : STAGE04 where type stage03 = Before.theorem
                  val definitions : Kernel.theorem list) =
struct
  structure C = ClassLaws (structure Before = Before structure S = S val definitions = definitions)
  structure Laws = C.Laws
  open Names CodeNames QuantifierNames SequentNames ReplacementNames LeibnizNames ExpressionNames ShapeNames
  open Terms S Laws.M.H.Tools.Rules Laws.M Laws.M.H Laws C
  val n3 = v "n3"
  fun apart xs = List.concat (List.map (fn s => List.mapPartial (fn t => if s = t then NONE else SOME (differ (s, t))) xs) xs)
  (* what holds for the fixed names, comprehension, and the meaning of each class *)
  val names = [n0, n1, n2, n3]
  val fixed = List.map assume (List.map (fn n => In (n, w)) names @ apart names) @ [nil_list]
  val comp = assume (comprehension (w, f, nf, sq))
  val [at_is, im_is, is_is, set_is, eq_is] = List.map assume shape_laws
  fun members known pairs = List.map (member_in known) pairs @ known
  fun all_members known xs = members known (List.concat (List.map (fn a => List.map (fn b => (a, b)) xs) xs))
  fun formula_of known t = by known (In (t, f))
  (* (the code for ts = the formula c), from the meaning; and both ways to replace one by the other *)
  fun means law ts known (t, c) = by (values law ts :: sets_of ts @ known) (Equal (t, term c))
  (* from a theorem about the formulas b, b' and equations (a = b), (a' = b'): the same about a, a'. These laws are about variables,
     because replacing a large code inside a formula takes long *)
  local
    val (a, a', b, b') = (v "k.a", v "k.a'", v "k.b", v "k.b'")
    fun moving xs pattern =
      let val hyps = [Equal (a, b), Equal (a', b'), pattern (b, b')]
      in close (xs @ ["k.a", "k.a'", "k.b", "k.b'"]) (given hyps (Q.replace (List.map assume (List.take (hyps, 2))) (assume (pattern (b, b'))) (pattern (a, a')))) end
    val formula_moves = moving [] (fn (a, _) => In (a, f))
    val free_moves = moving ["k.z"] (fn (a, _) => nf_of (z, a))
    val put_moves = moving ["k.z", "k"] (put (z, k))
    val ways_move = moving ["l"] (two_ways l)
    val proof_moves = moving ["l"] (fn (a, _) => proves l a)
    val implied_moves = moving ["l"] (fn (a, a') => proves l (To (a, a')))
    fun apply law ts es th p = let val ends = List.map Q.sides es in by (values law (ts @ List.map #1 ends @ List.map #2 ends) :: th :: es) p end
  in
    fun into_formula e th = let val a = #1 (Q.sides e) in apply formula_moves [] [e, e] th (In (a, f)) end
    fun into_free z e th = let val a = #1 (Q.sides e) in apply free_moves [z] [e, e] th (nf_of (z, a)) end
    fun into_proof l e th = let val a = #1 (Q.sides e) in apply proof_moves [l] [e, e] th (proves l a) end
    fun into_put (z, k) (e, e') th = apply put_moves [z, k] [e, e'] th (put (z, k) (#1 (Q.sides e), #1 (Q.sides e')))
    fun into_ways l (e, e') th = apply ways_move [l] [e, e'] th (two_ways l (#1 (Q.sides e), #1 (Q.sides e')))
    fun into_implied l (e, e') th = apply implied_moves [l] [e, e'] th (proves l (To (#1 (Q.sides e), #1 (Q.sides e'))))
  end
  fun user i = In (i, w) :: List.concat (List.map (fn n => [differ (n, i), differ (i, n)]) names)
  fun put_in known (z, k) pairs others c =           (* pairs: the leaves (a in b); others: leaves without a free k *)
    put_shape (List.map (fn t => use_law put_unchanged [z, k, t] known (put (z, k) (t, t))) others @
               List.map (member_put known (z, k)) pairs @ known) (z, k)
      (fn t => case List.find (fn (a, b) => Member (a, b) = t) pairs of
         SOME (a, b) => Member (if a = k then z else a, if b = k then z else b) | NONE => t) c
  fun two_law known l (c, c') th = by [th] (two_ways l (term c', term c))

  (* ---- (i = j) ---- *)
  val i_j = [In (i, w), In (j, w), differ (n0, i), differ (n0, j)]
  fun eq_meaning known (i, j) = means eq_is [i, j] known (Eq (i, j), same n0 (i, j))
  val eq_formula = law ["i", "j"] [In (i, w), In (j, w)] (fn known =>
    let val more = members (fixed @ known) [(n0, i), (n0, j)]
    in into_formula (eq_meaning known (i, j)) (formula more (same n0 (i, j))) end)
  val eq_itself = law ["l", "i"] [at_l, In (i, w), differ (n0, i)] (fn known =>
    into_proof l (eq_meaning known (i, i)) (use_law reflexive [l, n0, i] (fixed @ known) (proves l (Same n0 (i, i)))))
  val eq_right = law ["m", "i", "j", "k"] ([In (m, ls), In (k, w)] @ i_j @ [proves m (Eq (i, j))]) (fn known =>
    let val e = into_proof m (Q.symmetric (eq_meaning known (i, j))) (List.last known)
        val r = use_law right_law [n0, i, j, m] (e :: fixed @ known) (right m (i, j))
    in by (values r [k] :: known) (two_ways m (Member (k, i), Member (k, j))) end)
  val eq_left = law ["m", "i", "j", "k"] ([In (m, ls), In (k, w), free_in_none (f, oc, nf) (n0, m)] @ i_j @ [proves m (Eq (i, j))]) (fn known =>
    let val e = into_proof m (Q.symmetric (eq_meaning known (i, j))) (List.last known)
        val known = e :: fixed @ known
        val r = use_law right_law [n0, i, j, m] known (right m (i, j))
        val t = use_law turned_law [n0, i, j, m] (r :: known) (proves m (Same n0 (j, i)))
        val l = use_law left_law [n0, i, j, m] (t :: known) (left m (i, j))
    in by (values l [k] :: known) (two_ways m (Member (i, k), Member (j, k))) end)
  val eq_free = law ["i", "j", "k.c"] (i_j @ [In (kc, w), Or (Equal (kc, n0), And (differ (kc, i), differ (kc, j)))]) (fn known =>
    into_free kc (eq_meaning known (i, j)) (use_law not_free_law [n0, i, j, kc] (fixed @ known) (nf_of (kc, Same n0 (i, j)))))
  (* (i = j) with z for i *)
  val eq_put = law ["k.z", "i", "j"] (i_j @ [In (z, w), differ (n0, z), differ (z, n0), differ (i, n0), differ (j, i)]) (fn known =>
    let val known = fixed @ known
        val known = members known [(n0, i), (n0, j), (n0, z)]
        val (_, th) = put_in known (z, i) [(n0, i), (n0, j)] [] (same n0 (i, j))
    in into_put (z, i) (eq_meaning known (i, j), eq_meaning known (z, j)) th end)
  (* (i = j) with z for j *)
  val eq_put_right = law ["k.z", "i", "j"] (i_j @ [In (z, w), differ (n0, z), differ (z, n0), differ (j, n0), differ (i, j)]) (fn known =>
    let val known = fixed @ known
        val known = members known [(n0, i), (n0, j), (n0, z)]
        val (_, th) = put_in known (z, j) [(n0, i), (n0, j)] [] (same n0 (i, j))
    in into_put (z, j) (eq_meaning known (i, j), eq_meaning known (i, z)) th end)

  (* th is about k, and the goal is the same about z, from the assumption (z = k) *)
  fun turn_to k th goal = Q.replace [Q.symmetric (assume (Equal (v "k.z", k)))] th goal
  (* ---- "i is a set", with the bound variable k ---- *)
  val set_meaning = fn known => fn (k, i) => means set_is [k, i] known (IsS (k, i), exists (k, member (i, k)))
  val set_formula = law ["i", "k"] [In (i, w), In (k, w)] (fn known =>
    into_formula (set_meaning known (k, i)) (formula (members known [(i, k)]) (exists (k, member (i, k)))))
  val set_free = law ["i", "k", "k.z"] [In (i, w), In (k, w), In (z, w), Or (Equal (z, k), And (differ (i, z), differ (k, z)))] (fn known =>
    let
      val known = members known [(i, k)]
      val goal = nf_of (z, IsS (k, i))
      val c = exists (k, member (i, k))
      val (one, two) = (Equal (z, k), And (differ (i, z), differ (k, z)))
      val here = discharge one (turn_to k (into_free k (set_meaning known (k, i)) (nf_shape known k c)) goal)
      val there = discharge two (into_free z (set_meaning known (k, i)) (nf_shape (use_law nf_member [z, i, k] (assume two :: known) (nf_of (z, Member (i, k))) :: known) z c))
    in by [here, there, List.nth (known, 4)] goal end)
  (* the same with another bound variable *)
  val set_renamed = law ["i", "j", "k"] (List.map (fn t => In (t, w)) [i, j, k] @ apart [i, j, k]) (fn known =>
    let
      val known = all_members (nil_list :: known) [i, j, k]
      fun is_set k = exists (k, member (i, k))
      fun way (j, k) =                                     (* from (exists j (i in j)): (exists k (i in k)) *)
        let val (m, more) = with_one known Nil (member (i, j))
            val (_, put_k) = put_in more (j, k) [(i, k)] [] (member (i, k))
            val th = use_law some_intro [m, j, k, Member (i, k), Member (i, j)] (put_k :: more) (proves m (term (is_set k)))
            val free = nf_shape (use_law nf_member [j, i, k] known (nf_of (j, Member (i, k))) :: known) j (is_set k)
        in use_law some_to [Nil, j, Member (i, j), term (is_set k)] (th :: free :: values free_in_nil [j] :: formula known (is_set k) :: more)
             (proves Nil (To (term (is_set j), term (is_set k)))) end
    in into_ways Nil (set_meaning known (j, i), set_meaning known (k, i)) (and_intro (way (j, k)) (way (k, j))) end)

  (* ---- "n is {i | p}" ---- *)
  fun class_body (i, p) = conj (V (IsS (n0, i)), V p)
  fun class_is n (i, p) = A (i, both (member (i, n), class_body (i, p)))
  fun class_meaning known (n, i, p) = means is_is [n, i, p] known (Is (n, i, p), class_is n (i, p))
  val (m, n) = (v "m", v "n")
  val n_i = [In (n, w), In (i, w)]
  fun class_known known (n, i) = use_law set_formula [i, n0] known (In (IsS (n0, i), f)) :: members known [(i, n)]
  val class_formula = law ["n", "i", "k.d"] (n_i @ [In (d, f)]) (fn known =>
    into_formula (class_meaning known (n, i, d)) (formula (class_known (fixed @ known) (n, i)) (class_is n (i, d))))
  val class_free = law ["n", "i", "k.d", "k.z"] (n_i @ [In (d, f), In (z, w), differ (n, z), Or (Equal (z, i), And (differ (i, z), nf_of (z, d)))]) (fn known =>
    let
      val known = class_known (fixed @ known) (n, i)
      val goal = nf_of (z, Is (n, i, d))
      val (one, two) = (Equal (z, i), And (differ (i, z), nf_of (z, d)))
      val here = discharge one (turn_to i (into_free i (class_meaning known (n, i, d)) (nf_shape known i (class_is n (i, d)))) goal)
      val zero = by (values set_free [i, n0, z] :: discharge (Equal (n0, z)) (Q.symmetric (assume (Equal (n0, z)))) :: assume two :: known) (nf_of (z, IsS (n0, i)))
      val more = zero :: use_law nf_member [z, i, n] (assume two :: known) (nf_of (z, Member (i, n))) :: assume two :: known
      val there = discharge two (into_free z (class_meaning known (n, i, d)) (nf_shape more z (class_is n (i, d))))
    in by (here :: there :: known) goal end)
  val class_same = law ["l", "n", "i", "k.d", "k.d'"] ([at_l] @ n_i @ [In (d, f), In (d', f), free_in_none (f, oc, nf) (i, l), two_ways l (d, d')]) (fn known =>
    let val known = class_known (fixed @ known) (n, i)
        val th = same_shape known l (class_is n (i, d), class_is n (i, d'))
    in into_ways l (class_meaning known (n, i, d), class_meaning known (n, i, d')) th end)
  val class_put = law ["k.z", "k", "n", "i", "k.d", "k.d'"] (n_i @ [In (z, w), In (k, w), In (d, f), In (d', f), differ (n, k), differ (i, k), differ (n0, k),
      differ (i, z), put (z, k) (d, d')]) (fn known =>
    let val known = class_known (fixed @ known) (n, i)
        val still = [use_law nf_member [k, i, n] known (nf_of (k, Member (i, n))),
                     by (values set_free [i, n0, k] :: known) (nf_of (k, IsS (n0, i)))]
        val still = List.map (fn t => use_law put_unchanged [z, k, t] (still @ known) (put (z, k) (t, t))) [Member (i, n), IsS (n0, i)]
        val (_, th) = put_shape (still @ known) (z, k) (fn t => if t = d then d' else t) (class_is n (i, d))
    in into_put (z, k) (class_meaning known (n, i, d), class_meaning known (n, i, d')) th end)
  val class_says = law ["n", "i", "k.d"] (n_i @ [In (d, f)]) (fn known =>
    let val known = class_known (fixed @ known) (n, i)
        val (c, iff) = (class_is n (i, d), both (member (i, n), class_body (i, d)))
        val (m, more) = with_one known Nil c
        val th = without (use_law itself [m, i, term iff] (formula known iff :: more) (proves m (term iff)) :: more) Nil (c, iff)
    in into_implied Nil (class_meaning known (n, i, d), Q.reflexive (term iff)) th end)
  val class_exists = law ["n", "i", "k.d"] (n_i @ [In (d, f), differ (n, i), differ (n0, i), nf_of (n, d)]) (fn known =>
    let val known = fixed @ known
    in by (values comp [n, i, n0, d, IsS (n0, i), Is (n, i, d)] :: set_meaning known (n0, i) :: class_meaning known (n, i, d) :: known)
         (proves Nil (Some (n, Is (n, i, d)))) end)
  fun named_moves one (two, three) th =
    let
      val (a, a', b, b') = (v "k.a", v "k.a'", v "k.b", v "k.b'")
      fun it (c, a, b) = two_ways (Cons (c, Nil)) (a, b)
      val hyps = [Equal (d, e), Equal (a, b), Equal (a', b')]
      val law = close ["k.d", "k.e", "k.a", "k.b", "k.a'", "k.b'"] (given (hyps @ [it (e, b, b')])
        (Q.replace (List.map assume hyps) (assume (it (e, b, b'))) (it (d, a, a'))))
      val es = [one, two, three]
    in by (values law (List.concat (List.map (fn e => [#1 (Q.sides e), #2 (Q.sides e)]) es)) :: th :: es)
         (it (#1 (Q.sides one), #1 (Q.sides two), #1 (Q.sides three))) end
  (* if the class c is {i | d}, then (m = c) exactly if m is {i | d}; and the same for (m = i) in place of {i | d} *)
  val class_named = law ["m", "n", "i", "k.d"] (n_i @ [In (m, w), In (d, f), differ (i, m), differ (i, n), differ (n0, m), differ (n0, n)]) (fn known =>
    let val known = class_known (class_known (fixed @ known) (n, i)) (m, i)
        val b = class_body (i, d)
        val th = use_law given_same [i, n0, m, n, term b] (formula known b :: known)
          (two_ways (Cons (term (class_is n (i, d)), Nil)) (Same n0 (m, n), term (class_is m (i, d))))
    in named_moves (class_meaning known (n, i, d)) (eq_meaning known (m, n), class_meaning known (m, i, d)) th end)
  (* the same for a variable k in place of {i | d} *)
  val eq_named = law ["m", "n", "k"] ([In (m, w), In (n, w), In (k, w)] @ List.map (fn t => differ (n0, t)) [m, n, k]) (fn known =>
    let val known = members (fixed @ known) [(n0, m), (n0, n), (n0, k)]
        val th = use_law given_same [n0, n0, m, n, Member (n0, k)] known (two_ways (Cons (Same n0 (n, k), Nil)) (Same n0 (m, n), Same n0 (m, k)))
    in named_moves (eq_meaning known (n, k)) (eq_meaning known (m, n), eq_meaning known (m, k)) th end)
  val eq_exists = law ["n", "k"] ([In (n, w), In (k, w)] @ apart [n, k, n0]) (fn known =>
    let val known = fixed @ known
        val eqs = List.map (fn (i, j) => use_law eq_formula [i, j] known (In (Eq (i, j), f))) [(n, k), (k, k)]
        val known = values eq_itself [Nil, k] :: values eq_put [k, n, k] :: eqs @ known
    in use_law some_intro [Nil, k, n, Eq (n, k), Eq (k, k)] known (proves Nil (Some (n, Eq (n, k)))) end)

  (* ---- "there is n2 with d, and (x in n2)" ---- *)
  val (x, x') = (v "k.x", v "k.x'")
  fun im_code (x, d) = exists (n2, conj (V d, member (x, n2)))
  fun im_meaning known (x, d) = means im_is [x, d] known (Im (x, d), im_code (x, d))
  val x_d = [In (x, w), In (d, f)]
  fun turned (s, t) = discharge (Equal (s, t)) (Q.symmetric (assume (Equal (s, t))))
  val im_formula = law ["k.x", "k.d"] x_d (fn known =>
    into_formula (im_meaning known (x, d)) (formula (members (fixed @ known) [(x, n2)]) (im_code (x, d))))
  (* free: z is not free in the formula. In general, and for the bound variable *)
  val im_bound = law ["k.x", "k.d"] x_d (fn known =>
    into_free n2 (im_meaning known (x, d)) (nf_shape (members (fixed @ known) [(x, n2)]) n2 (im_code (x, d))))
  val im_free = law ["k.x", "k.d", "k.z"] (x_d @ [In (z, w), differ (n2, z), differ (x, z), nf_of (z, d)]) (fn known =>
    let val known = members (fixed @ known) [(x, n2)]
    in into_free z (im_meaning known (x, d)) (nf_shape (use_law nf_member [z, x, n2] known (nf_of (z, Member (x, n2))) :: known) z (im_code (x, d))) end)
  val im_ways = law ["l", "k.x", "k.x'", "k.d", "k.d'"] ([at_l] @ x_d @ [In (x', w), In (d', f), free_in_none (f, oc, nf) (n2, l),
      two_ways l (d, d'), two_ways l (Member (x, n2), Member (x', n2))]) (fn known =>
    let val known = members (fixed @ known) [(x, n2), (x', n2)]
    in into_ways l (im_meaning known (x, d), im_meaning known (x', d')) (same_shape known l (im_code (x, d), im_code (x', d'))) end)
  val im_put = law ["k.z", "k", "k.x", "k.x'", "k.d", "k.d'"] (x_d @ [In (x', w), In (d', f), In (z, w), In (k, w), becomes (x, x'), differ (n2, k), differ (n2, z),
      put (z, k) (d, d')]) (fn known =>
    let val known = members (Q.reflexive n2 :: fixed @ known) [(x, n2), (x', n2)]
        val th = use_law put_in_member [z, k, x, n2, x', n2] known (put (z, k) (Member (x, n2), Member (x', n2)))
        val (_, th) = put_shape (th :: known) (z, k) (fn t => if t = d then d' else Member (x', n2)) (im_code (x, d))
    in into_put (z, k) (im_meaning known (x, d), im_meaning known (x', d')) th end)
  (* if d is (n2 = k): it is (x in k) *)
  fun eq_in known pairs = List.map (fn (i, j) => use_law eq_formula [i, j] known (In (Eq (i, j), f))) pairs @ known
  val im_variable = law ["k.x", "k"] ([In (x, w), differ (x, n2), differ (n0, x), differ (x, n0)] @ user k) (fn known =>
    let
      val known = eq_in (members (fixed @ known) [(x, n2), (x, k)]) [(n2, k), (k, k)]
      val (e, e') = (Eq (n2, k), Eq (k, k))
      val here =
        let val (m, more) = with_one known Nil (V e)
            val th = use_law eq_right [m, n2, k, x] more (two_ways m (Member (x, n2), Member (x, k)))
        in without (th :: more) Nil (V e, T (member (x, n2), member (x, k))) end
      val put_it = use_law put_in_member [k, n2, x, n2, x, k] (List.map Q.reflexive [x, n2, k] @ known) (put (k, n2) (Member (x, n2), Member (x, k)))
      val th = use_law one_point [k, n2, e, e', Member (x, n2), Member (x, k)]
        (here :: put_it :: values eq_itself [Nil, k] :: values eq_put [k, n2, k] :: use_law nf_member [n2, x, k] known (nf_of (n2, Member (x, k))) :: known)
        (two_ways Nil (term (im_code (x, e)), Member (x, k)))
    in into_ways Nil (im_meaning known (x, e), Q.reflexive (Member (x, k))) th end)
  (* if d is "n2 is {i | u}", for x = i: it is "i is a set, and u" *)
  val im_class = law ["i", "k.u"] (user i @ [In (u, f), nf_of (n2, u)]) (fn known =>
    let
      val known = class_known (fixed @ known) (n2, i)
      val b = class_body (i, u)
      val c = Is (n2, i, u)
      val known = use_law class_formula [n2, i, u] known (In (c, f)) :: formula known b ::
        use_law set_free [i, n0, n2] known (nf_of (n2, IsS (n0, i))) :: known
      val th = use_law there_is_one [n2, c, Member (i, n2), term b]
        (nf_shape known n2 b :: values class_says [n2, i, u] :: use_law class_exists [n2, i, u] known (proves Nil (Some (n2, c))) :: known)
        (two_ways Nil (term (im_code (i, c)), term b))
    in into_ways Nil (im_meaning known (i, c), Q.reflexive (term b)) th end)

  (* ---- "there is n1 with d, and Im (n1, e)" ---- *)
  fun at_code (d, e) = exists (n1, conj (V d, V (Im (n1, e))))
  fun at_meaning known (d, e) = means at_is [d, e] known (At (d, e), at_code (d, e))
  val d_e = formulas_here [d, e]
  fun im_in known ts = List.map (fn (x, d) => use_law im_formula [x, d] known (In (Im (x, d), f))) ts @ known
  val at_formula = law ["k.d", "k.e"] d_e (fn known =>
    into_formula (at_meaning known (d, e)) (formula (im_in (fixed @ known) [(n1, e)]) (at_code (d, e))))
  val at_bound = law ["k.d", "k.e"] d_e (fn known =>
    into_free n1 (at_meaning known (d, e)) (nf_shape (im_in (fixed @ known) [(n1, e)]) n1 (at_code (d, e))))
  fun at_free_law proof = fn (z : term) => fn known =>
    let val known = im_in (fixed @ known) [(n1, e)]
    in into_free z (at_meaning known (d, e)) (nf_shape (proof known :: known) z (at_code (d, e))) end
  val at_bound2 = law ["k.d", "k.e"] (d_e @ [nf_of (n2, d)]) (at_free_law (fn known => use_law im_bound [n1, e] known (nf_of (n2, Im (n1, e)))) n2)
  val at_free = law ["k.d", "k.e", "k.z"] (d_e @ [In (z, w), differ (n1, z), differ (n2, z), nf_of (z, d), nf_of (z, e)])
    (at_free_law (fn known => use_law im_free [n1, e, z] known (nf_of (z, Im (n1, e)))) z)
  val at_ways = law ["l", "k.d", "k.d'", "k.e", "k.e'"] ([at_l] @ formulas_here [d, d', e, e'] @ List.map (fn n => free_in_none (f, oc, nf) (n, l)) [n1, n2] @
      [two_ways l (d, d'), two_ways l (e, e')]) (fn known =>
    let val known = im_in (members (fixed @ known) [(n1, n2)]) [(n1, e), (n1, e')]
        val itself = use_law same_itself [l, Member (n1, n2)] known (two_ways l (Member (n1, n2), Member (n1, n2)))
        val known = use_law im_ways [l, n1, n1, e, e'] (itself :: known) (two_ways l (Im (n1, e), Im (n1, e'))) :: known
    in into_ways l (at_meaning known (d, e), at_meaning known (d', e')) (same_shape known l (at_code (d, e), at_code (d', e'))) end)
  val at_put = law ["k.z", "k", "k.d", "k.d'", "k.e", "k.e'"] (formulas_here [d, d', e, e'] @ [In (z, w), In (k, w)] @
      List.concat (List.map (fn n => [differ (n, k), differ (n, z)]) [n1, n2]) @ [put (z, k) (d, d'), put (z, k) (e, e')]) (fn known =>
    let val known = im_in (Q.reflexive n1 :: fixed @ known) [(n1, e), (n1, e')]
        val im = use_law im_put [z, k, n1, n1, e, e'] known (put (z, k) (Im (n1, e), Im (n1, e')))
        val (_, th) = put_shape (im :: known) (z, k) (fn t => if t = d then d' else Im (n1, e')) (at_code (d, e))
    in into_put (z, k) (at_meaning known (d, e), at_meaning known (d', e')) th end)
  (* if d is (n1 = i): it is Im (i, e) *)
  val at_variable = law ["i", "k.e"] (user i @ [In (e, f), nf_of (n1, e)]) (fn known =>
    let
      val known = im_in (eq_in (members (fixed @ known) [(n1, n2), (i, n2)]) [(n1, i), (i, i)]) [(n1, e), (i, e)]
      val (c, c') = (Eq (n1, i), Eq (i, i))
      val here =
        let val (m, more) = with_one known Nil (V c)
            fun free n = use_law none_free [n, c] (use_law eq_free [n1, i, n] (Q.reflexive n0 :: more) (nf_of (n, c)) :: more) (free_in_none (f, oc, nf) (n, m))
            val th = use_law eq_left [m, n1, i, n2] (free n0 :: more) (two_ways m (Member (n1, n2), Member (i, n2)))
            val same = use_law same_itself [m, e] more (two_ways m (e, e))
            val th = use_law im_ways [m, n1, i, e, e] (same :: th :: free n2 :: more) (two_ways m (Im (n1, e), Im (i, e)))
        in without (and_left th :: more) Nil (V c, T (V (Im (n1, e)), V (Im (i, e)))) end
      val same = use_law put_unchanged [i, n1, e] known (put (i, n1) (e, e))
      val put_im = use_law im_put [i, n1, n1, i, e, e] (same :: List.map Q.reflexive [n1, i] @ known) (put (i, n1) (Im (n1, e), Im (i, e)))
      val th = use_law one_point [i, n1, c, c', Im (n1, e), Im (i, e)]
        (here :: put_im :: values eq_itself [Nil, i] :: values eq_put [i, n1, i] :: use_law im_free [i, e, n1] known (nf_of (n1, Im (i, e))) :: known)
        (two_ways Nil (term (at_code (c, e)), Im (i, e)))
    in into_ways Nil (at_meaning known (c, e), Q.reflexive (Im (i, e))) th end)

  (* ---- the translation of (i in k), for variables i and k, is equivalent to it ---- *)
  fun follow known (c1, c2, c3) one two =
    use_law same_follow [Nil, term c1, term c2, term c3] (one :: two :: List.map (formula known) [c1, c2, c3] @ known) (two_ways Nil (term c1, term c3))
  fun old_atom_of (i, k) = At (Eq (n1, i), Eq (n2, k))
  val old_atom = law ["i", "k"] (user i @ user k) (fn known =>
    let
      val known = im_in (eq_in (members (fixed @ known) [(i, k)]) [(n1, i), (n2, k)]) [(i, Eq (n2, k))]
      val whole = old_atom_of (i, k)
      val known = use_law at_formula [Eq (n1, i), Eq (n2, k)] known (In (whole, f)) :: use_law eq_free [n2, k, n1] known (nf_of (n1, Eq (n2, k))) :: known
      val one = use_law at_variable [i, Eq (n2, k)] known (two_ways Nil (whole, Im (i, Eq (n2, k))))
      val two = use_law im_variable [i, k] known (two_ways Nil (Im (i, Eq (n2, k)), Member (i, k)))
    in follow known (V whole, V (Im (i, Eq (n2, k))), member (i, k)) one two end)

  (* ---- the translation of ((i in {i | p}) iff (i is a set and p)) is a theorem; u: the translation of p ---- *)
  val set_translated = law ["i", "k"] (user i @ user k @ apart [i, k]) (fn known =>
    let
      val known = members (fixed @ known) [(i, k)]
      val eqs = eq_in known [(n1, i), (n2, k)]
      val a = V (old_atom_of (i, k))
      val a_in = use_law at_formula [Eq (n1, i), Eq (n2, k)] eqs (In (old_atom_of (i, k), f))
      val sets = List.map (fn j => use_law set_formula [i, j] known (In (IsS (j, i), f))) [k, n0]
      val known = a_in :: values free_in_nil [k] :: sets @ known
      val th = two_law known Nil (a, member (i, k)) (use_law old_atom [i, k] known (two_ways Nil (old_atom_of (i, k), Member (i, k))))
      val th = same_shape (th :: known) Nil (exists (k, member (i, k)), exists (k, a))
      val th = into_ways Nil (set_meaning known (k, i), Q.reflexive (term (exists (k, a)))) th
    in follow known (V (IsS (n0, i)), V (IsS (k, i)), exists (k, a)) (use_law set_renamed [i, n0, k] known (two_ways Nil (IsS (n0, i), IsS (k, i)))) th end)
  fun class_law_of (i, k, u) = both (V (At (Eq (n1, i), Is (n2, i, u))), conj (exists (k, V (old_atom_of (i, k))), V u))
  val class_law = law ["i", "k", "k.u"] (user i @ user k @ apart [i, k] @ [In (u, f), nf_of (n1, u), nf_of (n2, u)]) (fn known =>
    let
      val known = eq_in (fixed @ known) [(n1, i), (n2, k)]
      val c = Is (n2, i, u)
      val whole = At (Eq (n1, i), c)
      val known = use_law class_formula [n2, i, u] known (In (c, f)) :: use_law set_formula [i, n0] known (In (IsS (n0, i), f)) ::
        use_law at_formula [Eq (n1, i), Eq (n2, k)] known (In (old_atom_of (i, k), f)) :: known
      val known = use_law im_formula [i, c] known (In (Im (i, c), f)) :: use_law at_formula [Eq (n1, i), c] known (In (whole, f)) ::
        use_law class_free [n2, i, u, n1] known (nf_of (n1, c)) :: known
      val some = exists (k, V (old_atom_of (i, k)))
      val one = use_law at_variable [i, c] known (two_ways Nil (whole, Im (i, c)))
      val two = use_law im_class [i, u] known (two_ways Nil (Im (i, c), term (class_body (i, u))))
      val th = follow known (V whole, V (Im (i, c)), class_body (i, u)) one two
      (* for "i is a set": its translation. As a variable, so that same_shape does not look into it *)
      val set = use_law set_translated [i, k] known (two_ways Nil (IsS (n0, i), term some))
      val last = conj (V (term some), V u)
      val more = set :: formula known some :: known
      val th = follow more (V whole, class_body (i, u), last) th (same_shape more Nil (class_body (i, u), last))
    in use_law join_both [Nil, whole, term last] (th :: formula more last :: known) (proves Nil (term (class_law_of (i, k, u)))) end)

  (* ---- a term for the variable i: u is a formula about the class n (n3), u' is u with n for i, and from e, "n is the term", follows
          that u' is d. There is such a class n. Then ((all i u) -> d) ---- *)
  val put_term = law ["n", "i", "k.e", "k.u", "k.u'", "k.d"] ([In (n, w), In (i, w)] @ formulas_here [e, u, u', d] @
    [put (n, i) (u, u'), nf_of (n, u), nf_of (n, d), two_ways (Cons (e, Nil)) (u', d), proves Nil (Some (n, e)), differ (n, i)]) (fn known =>
      let
        val known = nil_list :: known
        val all_u = A (i, V u)
        val (l, more) = with_one known Nil all_u
        val (m, more') = with_one more l (V e)
        (* (u' -> d) from the longer list *)
        val step = without known Nil (V e, T (V u', V d))
        val step = detach (moved (step :: more') m (T (V e, T (V u', V d))) :: more') m (V e, T (V u', V d))
        val every = use_law weaker [l, e, term all_u] more' (proves m (term all_u))
        val at_n = use_law instance [m, n, i, u, u'] (every :: more') (proves m u')
        val inner = detach (at_n :: step :: more') m (V u', V d)
        val free = use_law free_in_more [Nil, n, term all_u] (nf_shape known n all_u :: values free_in_nil [n] :: more) (free_in_none (f, oc, nf) (n, l))
        val th = use_law some_elim [l, n, e, d] (inner :: free :: moved more l (exists (n, V e)) :: more) (proves l d)
      in without (th :: more) Nil (all_u, V d) end)

  (* ---- there is a class for each kind of formula: so in a theorem that has the laws of ShapeNames.shapes as assumptions, and does
          not speak about these classes, the laws are left out ---- *)
  val element_moves =
    let val hyps = [Equal (a, b), Equal (x, x'), In (b, x')]
    in close ["k.a", "k.b", "k.x", "k.x'"] (given hyps (Q.replace (List.map assume (List.take (hyps, 2))) (assume (In (b, x'))) (In (a, x)))) end
  (* the class for a shape, and its law *)
  fun shape_class (_, xs, t) =
    let
      val all = xs @ ["k.y"]
      val primes = List.map (fn x => x ^ "'") all
      val (vs, ws) = (List.map v xs, List.map (fn x => v (x ^ "'")) xs)
      val (y, y') = (v "k.y", v "k.y'")
      val t' = List.foldl (fn (x, t) => substitute_in_term (v (x ^ "'"), x, t)) t xs
      (* z is the pair of the arguments and y', and y' is in the code for them *)
      fun parts z = List.foldr And (In (y', t')) (List.map Set (ws @ [y']) @ [Equal (z, Ordered (tuple ws, y'))])
      val class = Class ("k.z", List.foldr Exists (parts (v "k.z")) primes)
      val pair = Ordered (tuple vs, y)
      val some = List.foldr Exists (parts pair) primes
      val value = value_for class vs
      val in_class = Q.replace [] (N.member (pair, class)) (Iff (In (pair, class), And (Set pair, some)))
      val in_value = Q.replace [] (N.member (y, value)) (Iff (In (y, value), And (Set y, In (pair, class))))
      val hyps = List.map Set vs
      val known = List.map assume hyps @ tuple_sets vs
      val there =
        let
          val h = assume (In (y, value))
          val known = N.element_is_set h :: h :: known
          fun go [] th =
                let
                  val more = th :: known @ tuple_sets ws
                  val equal = by (th :: pair_parts (tuple vs, y) (tuple ws, y') :: more) (And (Equal (tuple vs, tuple ws), Equal (y, y')))
                  val more = equal :: tuple_parts vs ws @ more
                  val eqs = List.map (fn (s, t) => by more (Equal (s, t))) (ListPair.zipEq (vs, ws))
                in by (values element_moves [y, y', t, t'] :: Q.equal eqs (t, t') :: more) (In (y, t)) end
            | go (x :: xs) th = take x th (go xs)
        in discharge (In (y, value)) (go primes (by [in_value, in_class, h] some)) end
      val back =
        let
          val h = assume (In (y, t))
          val known = N.element_is_set h :: h :: known
          val known = pair_set (tuple vs, y) :: known
          (* with the values for the first variables *)
          fun with_values [] p = p | with_values ((x, z) :: more) p = with_values more (substitute (v x, z, p))
          fun go [] _ = by (Q.reflexive pair :: known) (with_values (ListPair.zipEq (all, primes)) (parts pair))
            | go ((x, z) :: more) done =
                witness (v x, z, with_values done (List.foldr Exists (parts pair) (List.map #2 more))) (go more (done @ [(x, z)]))
          val th = go (ListPair.zipEq (all, primes)) []
        in discharge (In (y, t)) (by (in_value :: in_class :: th :: known) (In (y, value))) end
      val law = close xs (given hyps (Q.from_elements (generalisation "k.y" (and_intro there back))))
    in (class, law) end
  fun without_law proved th = case statement th of Implies (h, _) => use (Q.replace [] proved h) th | _ => raise Fail "without_shapes"
  fun without_shapes th =
    List.foldl (fn ((shape as (g, _, _), law), th) =>
      let val (class, proved) = shape_class shape
      in without_law proved (values (generalisation g (discharge law th)) [class]) end) th (ListPair.zipEq (shapes, shape_laws))
end;
