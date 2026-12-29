(* theory_chain/SetTheory/nothing_new.ML: the theorem that justifies Stage04, proved in Stage04 for coded formulas: a formula without
   class terms that Stage04 proves is a theorem of Stage03. Load after class_terms.ML. Untrusted: each step is made by S.

   It is the theorem nothing_new of ../Stage00/workshop/class_terms, proved without BASE. ../Stage04/THEOREM.md has the proof on
   paper. *)
functor NothingNew (structure Before : STAGE03 structure S : STAGE04 where type stage03 = Before.theorem
                    val definitions : Kernel.theorem list) :
sig
  (* u, w, s, n0, n1, n2, n3: Stage04 has the variables in u, Stage01 to Stage03 have those in w, and s is the class of the axioms of
     set theory. If the premises hold, then: each formula without class terms that Stage04 proves without assumptions is a theorem
     of Stage01. The premises, in this order: u is a part of w; n0 to n3 are different, in w and not in u; no code of a class term is
     in u; Stage01 proves extensionality, and comprehension *)
  val stage04_nothing_new : S.theorem
end =
struct
  structure Laws4 = ClassTerms (structure Before = Before structure S = S val definitions = definitions)
  structure Tr = Laws4.Tr
  structure E4 = Laws4.E4
  structure Laws = Tr.Laws
  open Names CodeNames QuantifierNames SequentNames ReplacementNames LeibnizNames ExpressionNames ShapeNames TranslationNames ListNames
  open Terms S Laws.M.H.Tools.Rules Laws.M Laws.M.H Laws Tr.A.C Tr.A Tr Laws4

  (* ---- lists: m has the translations of the formulas in the list l ---- *)
  fun is_formula4 known x = by (values f4_law [x] :: E4.code_is_set known x :: known) (In (x, f4))
  fun expression_of known x = by (values f4_law [x] :: E4.code_is_set known x :: known) (is_a fo x)
  fun lists_match (l, m) = In (Ordered (l, m), tl)
  (* for each formula in l its translation is in m, and each formula in m is the translation of one in l *)
  fun there_in (l, m) = Forall ("k.x", Forall ("k.y", chain [Set x, Set (v "k.y"), In (Ordered (x, l), oc4), tx (fo, n1, x, v "k.y")] (In (Ordered (v "k.y", m), oc))))
  fun back_in (l, m) = Forall ("k.y", chain [Set (v "k.y"), In (Ordered (v "k.y", m), oc)]
    (Exists ("k.x", And (Set x, And (In (Ordered (x, l), oc4), tx (fo, n1, x, v "k.y"))))))
  fun lists_body ts = case ts of [l, m] => And (In (l, ls4), And (In (m, ls), And (there_in (l, m), back_in (l, m)))) | _ => raise Fail "lists"
  val lists_v =
    let
      val (kx, ky) = (v "k.x", v "k.y")
      val [p1, q1, l1] = List.map (fn x => v (x ^ "'")) ["p", "q", "l"]
      (* nothing occurs in the empty list of Stage04 *)
      val nothing4 =
        let val known = [assume (Set kx), code_set 5 []]
        in E4.invert occurs4 (occurs_clauses (f4, ls4)) [kx, Nil] False (sets_of [p1, q1, l1] @ List.map (fn t => set_from f4 t) [p1, q1] @ set_from ls4 l1 :: known)
             (fn _ => fn _ => fn _ => raise Fail "nothing occurs in the empty list") end
      fun result (l, m) known there back =
        let
          val th = [E4.code_is_set known l, E4.code_is_set known m]
        in to_tuple lists_body [l, m] th (by (generalisation "k.x" (generalisation "k.y" there) :: generalisation "k.y" back :: known) (lists_body [l, m])) end
    in over_tuples [a, b] translated_list lists_body
      [fn known =>
         let
           val known = code_set 5 [] :: closed_by lists4 0 [] :: nil_list :: known
           val there = given [Set kx, Set ky, In (Ordered (kx, Nil), oc4), tx (fo, n1, kx, ky)] (by [nothing4, assume (In (Ordered (kx, Nil), oc4))] (In (Ordered (ky, Nil), oc)))
           val back_hyps = [Set ky, In (Ordered (ky, Nil), oc)]
           val back = given back_hyps (by (values nothing_in_nil [ky] :: List.map assume back_hyps) (Exists ("k.x", And (Set kx, And (In (Ordered (kx, Nil), oc4), tx (fo, n1, kx, ky))))))
         in result (Nil, Nil) known there back end,
       fn known =>
         let
           val known = learn (fo, n1, p, r) (E4.code_is_set known fo :: name_sets @ known)
           val here = from_tuple lists_body [l, m] known
           val known = here :: known
           val known = is_formula4 known p :: known
           val (pl, rm) = (Cons (p, l), Cons (r, m))
           val known = cons_in known (r, m) :: E4.code_is_set known rm :: E4.code_is_set known pl :: known
           val known = by (closed_by lists4 1 [p, l] :: known) (In (pl, ls4)) :: known
           val there_hyps = [Set kx, Set ky, In (Ordered (kx, pl), oc4), tx (fo, n1, kx, ky)]
           val there =
             let
               val known = List.map assume there_hyps @ known
               val known = learn (fo, n1, kx, ky) known
               val goal = In (Ordered (ky, rm), oc)
               val more = [set_from f4 p1, set_from f4 q1, set_from ls4 l1]
             in given there_hyps (use (assume (List.nth (there_hyps, 2))) (E4.invert occurs4 (occurs_clauses (f4, ls4)) [kx, pl] goal (more @ known) (fn n => fn known => fn es =>
                  if n = 0 then                             (* kx is p *)
                    let val same = Q.transitive (Q.equal es (kx, p1)) (Q.equal es (p1, p))
                        val moved = Q.replace [same] (by known (tx (fo, n1, kx, ky))) (tx (fo, n1, p, ky))
                        val e = unique (moved :: known) (fo, n1, p) (r, ky)
                    in Q.replace [e] (by (closed_by occurs 0 [r, m] :: pair_set (r, rm) :: known) (In (Ordered (r, rm), oc))) goal end
                  else
                    let val inside = moved_back es known (In (Ordered (p1, l1), oc4)) (In (Ordered (kx, l), oc4))
                    in by (values (by [here] (there_in (l, m))) [kx, ky] :: inside :: closed_by occurs 1 [ky, r, m] :: pair_set (ky, rm) :: known) goal end))) end
           val back_hyps = [Set ky, In (Ordered (ky, rm), oc)]
           fun some_x l y = Exists ("k.x", And (Set kx, And (In (Ordered (kx, l), oc4), tx (fo, n1, kx, y))))
           val back =
             let
               val known = List.map assume back_hyps @ known
               val either = by (values occurring_in_cons [ky, r, m] :: known) (Or (Equal (ky, r), In (Ordered (ky, m), oc)))
               val e = Equal (ky, r)
               val one = discharge e (Q.replace [assume e] (witness (p, "k.x", And (Set kx, And (In (Ordered (kx, pl), oc4), tx (fo, n1, kx, r))))
                 (by (closed_by occurs4 0 [p, l] :: pair_set (p, pl) :: known) (And (Set p, And (In (Ordered (p, pl), oc4), tx (fo, n1, p, r)))))) (some_x pl ky))
               val h = In (Ordered (ky, m), oc)
               val some = by (values (by [here] (back_in (l, m))) [ky] :: assume h :: known) (some_x l ky)
               val x1 = v "k.x1"
               val two = discharge h (take "k.x1" some (fn h => witness (x1, "k.x", And (Set kx, And (In (Ordered (kx, pl), oc4), tx (fo, n1, kx, ky))))
                 (let val known = learn (fo, n1, x1, ky) (h :: known)
                      val known = is_formula4 known x1 :: known
                  in by (closed_by occurs4 1 [x1, p, l] :: pair_set (x1, pl) :: known) (And (Set x1, And (In (Ordered (x1, pl), oc4), tx (fo, n1, x1, ky)))) end)))
             in given back_hyps (by [either, one, two] (some_x pl ky)) end
         in result (pl, rm) known there back end] end
  (* each list has one *)
  val list_exists_v =
    let fun body z = Exists ("k.y", And (Set ky, lists_match (z, ky)))
        val property = ("z", body (v "z"))
    in #induction lists4 property (ListPair.mapEq (fn (goal, step) => prove goal step) (#goals lists4 property,
      [fn known => witness (Nil, "k.y", And (Set ky, lists_match (Nil, ky)))
         (by (closed_by translated_list 0 [] :: code_set 5 [] :: pair_set (Nil, Nil) :: known) (And (Set Nil, lists_match (Nil, Nil)))),
       fn known =>
         let val known = set_from f4 p :: set_from ls4 l :: name_sets @ known
             val known = expression_of known p :: known
             val m = v "k.y2"
         in with_translation known "k.y1" p (fn (r, known) => take "k.y2" (by known (body l)) (fn h =>
              let val known = h :: known
                  val (pl, rm) = (Cons (p, l), Cons (r, m))
                  val set = E4.code_is_set known rm
              in witness (rm, "k.y", And (Set ky, lists_match (pl, ky)))
                   (by (closed_by translated_list 1 [p, l, r, m] :: set :: E4.code_is_set known pl :: pair_set (pl, rm) :: known) (And (Set rm, lists_match (pl, rm)))) end)) end])) end

  (* ---- the theorem: if Stage04 proves x from l, then Stage01 proves the translation of x from those of l ---- *)
  val (qx, th3) = (v "qx", v "th3")
  val stage04 = I.assumed qx (stage04_clauses (u4, f4, nx, sx, old, ls4, oc4, th3))
  (* a theorem of Stage03 without assumptions is one of Stage01 *)
  val stage03_in_stage01 = assume (Forall ("k.x", Implies (In (Ordered (Nil, v "k.x"), th3), proves Nil (v "k.x"))))
  val (kl, kx, ky, sx') = (v "k.l", v "k.x", v "k.y", v "seq.x")
  fun every_translation (l, x) = Forall ("k.l", Forall ("k.y", chain [Set kl, Set ky, lists_match (l, kl), tx (fo, n1, x, ky)] (proves kl ky)))
  fun correct ts = case ts of [l, x] => And (In (l, ls4), And (In (x, f4), every_translation (l, x))) | _ => raise Fail "correct"
  (* what follows from (l, m) in tl *)
  fun lists known (l, m) =
    from_tuple lists_body [l, m] (use (by known (lists_match (l, m))) (values lists_v [Ordered (l, m)]) :: E4.code_is_set known l :: E4.code_is_set known m :: known) :: known
  val primes = List.map (fn x => v (x ^ "'")) ["p", "q", "l"]
  val occurs_sets = sets_of primes @ List.map (set_from f4) (List.take (primes, 2)) @ [set_from ls4 (List.nth (primes, 2))]
  (* a formula in a list of Stage04 is a formula; the parts of (p -> q) and of a longer list *)
  val occurring4 =
    let val hyps = [Set x, Set l, In (Ordered (x, l), oc4)]
        val th = E4.invert occurs4 (occurs_clauses (f4, ls4)) [x, l] (In (x, f4)) (occurs_sets @ List.map assume (List.take (hyps, 2)))
          (fn _ => fn known => fn es => moved_back es known (In (hd primes, f4)) (In (x, f4)))
    in close ["k.x", "l"] (given hyps (use (assume (List.last hyps)) th)) end
  val second_part =
    let val hyps = [Set p, Set q, is_a fo (To (p, q))]
        val th = E4.invert E4.expressions (expression_clauses u4) [fo, To (p, q)] (is_a fo q) (List.map assume (List.take (hyps, 2)))
          (fn _ => fn known => fn es => moved_back es known (is_a fo (List.nth (primes, 1))) (is_a fo q))
    in close ["p", "q"] (given hyps (use (assume (List.last hyps)) th)) end
  val shorter_list =
    let
      val hyps = [Set p, Set l, In (Cons (p, l), ls4)]
      val known = List.map assume (List.take (hyps, 2))
      val l' = List.nth (primes, 2)
      val th = I.by_cases lists4 (list_clauses f4) (Cons (p, l)) (In (l, ls4)) (fn n => fn h =>
        let val known = h :: occurs_sets @ known
            val e = by known (Equal (Cons (p, l), if n = 0 then Nil else Cons (hd primes, l')))
        in case E4.solve known (Cons (p, l), if n = 0 then Nil else Cons (hd primes, l'), e) of
             E4.Clash th => by [th] (In (l, ls4))
           | E4.Equations es => moved_back es known (In (l', ls4)) (In (l, ls4)) end)
    in close ["p", "l"] (given hyps (use (assume (List.last hyps)) th)) end

  (* if some translation of x is provable without assumptions, then x is correct for each list. As the property of the pair (l, x) *)
  val from_provable =
    let
      val hyps = [Set l, Set x, In (l, ls4), In (x, f4), provable_y x]
      val known = List.map assume hyps @ name_sets
      val inner = [Set kl, Set ky, lists_match (l, kl), tx (fo, n1, x, ky)]
      val here = List.map assume inner @ E4.code_is_set name_sets fo :: known
      val here = lists here (l, kl)
      val y1 = v "k.y1"
      val th = take "k.y1" (assume (List.last hyps)) (fn h =>
        let val here = learn (fo, n1, x, y1) (h :: here)
            val same = unique here (fo, n1, x) (ky, y1)
        in Q.replace [same] (by (values anywhere [kl, y1] :: here) (proves kl y1)) (proves kl ky) end)
      val th = generalisation "k.l" (generalisation "k.y" (given inner th))
    in close ["l", "k.x"] (given hyps (to_tuple correct [l, x] known (by (th :: known) (correct [l, x])))) end

  (* the code of the law of class terms is a formula. For variables in place of the atoms, as for class_shape *)
  fun formula4_of known leaf c =                           (* a formula c that is written out is an expression *)
    case c of
      V t => leaf t
    | B => E4.clause_of E4.expressions 0 [] [fo, Bottom] known
    | T (c, d) => E4.clause_of E4.expressions 2 [term c, term d] [fo, To (term c, term d)] (formula4_of known leaf c :: formula4_of known leaf d :: known)
    | A (i, c) => E4.clause_of E4.expressions 3 [i, term c] [fo, All (i, term c)] (formula4_of known leaf c :: known)
  val class_is_formula =
    let val hyps = List.map Set [k, p, q, r, b, c] @ [In (k, u4)] @ List.map (is_a fo) [p, q, r] @ [Equal (b, Some (k, r)), Equal (c, Conj (b, p))]
        val known = List.map assume hyps
        val [b_is, c_is] = List.drop (known, 10)
        fun it known c = formula4_of known (fn t => by known (is_a fo t)) c
        val known = Q.replace [b_is] (it known (exists (k, V r))) (is_a fo b) :: known
        val known = Q.replace [c_is] (it known (conj (V b, V p))) (is_a fo c) :: known
    in close ["k", "p", "q", "r", "b", "c"] (given hyps (it known (both (V q, V c)))) end

  val correct_v =
    let
      fun start known = List.map (set_from f4) [p, q, r] @ List.map (set_from old) [p] @ List.map (set_from ls4) [l, m] @
        List.map (set_from u4) [i, k] @ E4.code_is_set name_sets fo :: E4.code_is_set name_sets te :: name_sets @ known
      fun finish known (l, x) th = to_tuple correct [l, x] [E4.code_is_set known l, E4.code_is_set known x] th
      (* x_in: x is an expression. proof: from the translations kl of l and ky of x *)
      fun step (l, x) x_in proof known =
        let
          val known = x_in known :: known
          val known = is_formula4 known x :: known
          val hyps = [Set kl, Set ky, lists_match (l, kl), tx (fo, n1, x, ky)]
          val here = learn (fo, n1, x, ky) (lists (List.map assume hyps @ known) (l, kl))
          val th = generalisation "k.l" (generalisation "k.y" (given hyps (proof here)))
        in finish known (l, x) (by (th :: known) (correct [l, x])) end
      fun without_assumptions (l, x) x_in some known =
        let val known = is_formula4 (x_in :: known) x :: known
        in by (values from_provable [l, x] :: some :: E4.code_is_set known x :: known) (of_tuple correct [l, x] (Ordered (l, x))) end
      fun in_code c known = formula4_of known (fn t => expression_of known t) c
      (* the parts ps of the formula c get translations; then that of c is written out, and ky is equal to it *)
      fun parts known ps c proof =
        let
          fun find found t = #2 (valOf (List.find (fn (x, _) => x = t) found))
          fun go [] _ found known =
                let val (c', th) = translated known (fn t => (V (find found t), by known (tx (fo, n1, t, find found t)))) c
                    val known = th :: E4.code_is_set known (term c') :: known
                    val same = unique known (fo, n1, term c) (ky, term c')
                in Q.replace [same] (proof (List.map (find found) ps) c' known) (proves kl ky) end
            | go (p :: ps) n found known =
                with_translation (expression_of known p :: known) ("k.y" ^ Int.toString n) p (fn (y, known) => go ps (n + 1) ((p, y) :: found) known)
        in go ps 1 [] known end
      fun axiom number ps c known =
        let val known = start known
        in step (l, term c) (in_code c) (fn known => parts known ps c (fn ys => fn c' => fn known => #rule (logic kl known) number ys c' known)) known end
      val (cp, cq, cr) = (V p, V q, V r)
      fun premise known (l, x) = from_tuple correct [l, x] (E4.code_is_set known l :: E4.code_is_set known x :: known)
      fun at_premise known (l, x) (m, y) =
        by (values (by [premise known (l, x)] (every_translation (l, x))) [m, y] :: E4.code_is_set known m :: E4.code_is_set known y :: known) (proves m y)
      (* for a formula sx' in the translation m of the list l: proof gets the formula of l *)
      fun each_in known (l, m) proof =
        let val hyps = [In (sx', f), In (Ordered (sx', m), oc)]
            val known = List.map assume hyps @ set_from f sx' :: known
            val some = by (values (by known (back_in (l, m))) [sx'] :: known) (Exists ("k.x", And (Set kx, And (In (Ordered (kx, l), oc4), tx (fo, n1, kx, sx')))))
            val x1 = v "k.x1"
        in generalisation "seq.x" (given hyps (take "k.x1" some (fn h =>
             let val known = learn (fo, n1, x1, sx') (h :: known)
             in proof x1 (is_formula4 known x1 :: known) end))) end
      fun absent_there known (i, x, y) =                   (* i is not free in the translation y of x *)
        by (values (from_tuple absent_body [fo, n1, x, y] (use (by known (tx (fo, n1, x, y))) (values absent_v [tuple [fo, n1, x, y]]) :: known)) [i] :: known)
          (nf_of (i, y))
    in over_tuples [a, b] stage04 correct
      [fn known =>                                         (* a theorem of Stage03 *)
         let
           val known = start known
           val h = by (use (by known (In (p, old))) (values old_v [p]) :: known) (old_is p)
           val some = take "k.y1" (and_right (and_right h)) (fn e =>
             let val y1 = v "k.y1"
                 val known = nil_list :: h :: values stage03_in_stage01 [p] :: learn (fo, n1, p, y1) (h :: e :: known)
             in witness (y1, "k.y", And (Set ky, And (tx (fo, n1, p, ky), proves Nil ky)))
                  (by (values mp_law [Nil, p, y1] :: known) (And (Set y1, And (tx (fo, n1, p, y1), proves Nil y1)))) end)
         in without_assumptions (l, p) (by [h] (is_a fo p)) some known end,
       axiom 1 [p, q] (T (cp, T (cq, cp))),
       axiom 2 [p, q, r] (T (T (cp, T (cq, cr)), T (T (cp, cq), T (cp, cr)))),
       axiom 3 [p] (T (T (T (cp, B), B), cp)),
       fn known =>                                         (* a term for a variable *)
         let
           val known = start known
           val parts4 = from_tuple (fn [s, i, k, x, y] => And (is_a k x, And (is_a k y, And (is_a te s, In (i, u4)))) | _ => raise Fail "put") [a, i, fo, p, q]
             (use (by known (In (tuple [a, i, fo, p, q], sx))) (values E4.put_is_expression [tuple [a, i, fo, p, q]]) :: known)
           val known = parts4 :: known
           val x = To (All (i, p), q)
           val known = is_formula4 known p :: is_formula4 known q :: known
         in step (l, x) (in_code (T (A (i, cp), cq))) (fn known => parts known [p, q] (T (A (i, cp), cq)) (fn ys => fn c' => fn known =>
              let val th = by (values instantiated ([a, i, p, q] @ ys) :: known) (proves Nil (term c'))
              in moved (th :: users [i] known) kl c' end)) known end,
       fn known =>
         let val known = users [i] (start known)
             val known = E4.absent_to_expression known (i, fo, p) :: known
             val known = is_formula4 known p :: known
             val c = T (A (i, T (cp, cq)), T (cp, A (i, cq)))
         in step (l, term c) (in_code c) (fn known => parts known [p, q] c (fn ys => fn c' => fn known =>
              #rule (logic kl known) 6 (i :: ys) c' (absent_there known (i, p, hd ys) :: known))) known end,
       fn known =>                                         (* the law of class terms *)
         let
           val known = start known
           val known = expression_of known p :: known
           fun variable i = E4.clause_of E4.expressions 4 [i] [te, i] known
           val class = E4.clause_of E4.expressions 5 [i, p] [te, Abstract (i, p)] known
           val one = E4.clause_of E4.expressions 1 [i, k] [fo, Member (i, k)] (variable i :: variable k :: known)
           val two = E4.clause_of E4.expressions 1 [i, Abstract (i, p)] [fo, Member (i, Abstract (i, p))] (variable i :: class :: known)
           val a_in = Q.replace [by known (Equal (a, Member (i, Abstract (i, p))))] two (is_a fo a)
           val x = Both (a, c)
           val x_in = by (values class_is_formula [k, p, a, Member (i, k), b, c] :: one :: a_in :: E4.code_is_set known (Member (i, k)) :: known) (is_a fo x)
           val some = with_translation known "k.y1" p (fn (y, known) => by (values class_translated [i, k, p, y, a, b, c] :: known) (provable_y x))
         in without_assumptions (l, x) x_in some known end,
       fn known =>                                         (* an assumption *)
         let val known = start known
             val known = sets_of [p] @ known
             val x_in = by (values occurring4 [p, l] :: known) (In (p, f4))
         in step (l, p) (fn known => expression_of (x_in :: known) p) (fn known =>
              let val there = by (values (by known (there_in (l, kl))) [p, ky] :: known) (In (Ordered (ky, kl), oc))
              in by (closed_by sequents 6 [kl, ky] :: there :: pair_set (kl, ky) :: known) (proves kl ky) end) known end,
       fn known =>                                         (* from p and (p -> q): q *)
         let val known = start known
             val pq = To (p, q)
             val known = premise known (l, p) :: premise known (l, pq) :: known
             val known = expression_of known pq :: known
         in step (l, q) (fn known => by (values second_part [p, q] :: known) (is_a fo q)) (fn known =>
              with_translation (expression_of known p :: known) "k.y1" p (fn (y, known) =>
                let val both_y = To (y, ky)
                    val known = E4.code_is_set known both_y :: known
                    val known = by (values tx_to [p, q, y, ky] :: known) (tx (fo, n1, pq, both_y)) :: known
                in by (values mp_law [kl, y, ky] :: at_premise known (l, p) (kl, y) :: at_premise known (l, pq) (kl, both_y) :: known) (proves kl ky) end)) known end,
       fn known =>                                         (* from p: (all i p) *)
         let val known = users [i] (start known)
             val known = premise known (l, p) :: known
         in step (l, All (i, p)) (in_code (A (i, cp))) (fn known => parts known [p] (A (i, cp)) (fn ys => fn c' => fn known =>
              let
                val y = hd ys
                val none = each_in known (l, kl) (fn x1 => fn known =>
                  let val there = by (values (by known (absent_in_all (f4, oc4, nx) (i, l))) [x1] :: known) (absent (i, fo, x1))
                  in absent_there (there :: known) (i, x1, sx') end)
              in by (values general [kl, i, y] :: none :: at_premise known (l, p) (kl, y) :: known) (proves kl (term c')) end)) known end,
       fn known =>                                         (* from q, with the assumption p: (p -> q) *)
         let val known = start known
             val pl = Cons (p, l)
             val known = premise known (pl, q) :: known
             val known = by (values shorter_list [p, l] :: known) (In (l, ls4)) :: known
         in step (l, To (p, q)) (in_code (T (cp, cq))) (fn known => parts known [p, q] (T (cp, cq)) (fn ys => fn c' => fn known =>
              let
                val (y, z) = (hd ys, List.nth (ys, 1))
                val yl = Cons (y, kl)
                val known = E4.code_is_set known yl :: E4.code_is_set known pl :: known
                val longer = by (closed_by translated_list 1 [p, l, y, kl] :: pair_set (pl, yl) :: known) (lists_match (pl, yl))
              in by (values without_it [kl, y, z] :: at_premise (longer :: known) (pl, q) (yl, z) :: known) (proves kl (term c')) end)) known end,
       fn known =>                                         (* a longer list *)
         let val known = start known
             val known = premise known (l, p) :: known
         in step (m, p) (fn known => expression_of known p) (fn known =>
              let val some = by (use (by known (In (l, ls4))) (values list_exists_v [l]) :: known) (Exists ("k.y", And (Set ky, lists_match (l, ky))))
                  val t = v "k.t"
              in take "k.t" some (fn h =>
                   let
                     val known = lists (h :: known) (l, t)
                     val inside = each_in known (l, t) (fn x1 => fn known =>
                       let val there = by (values (by known (contained (f4, oc4) (l, m))) [x1] :: known) (In (Ordered (x1, m), oc4))
                       in by (values (by known (there_in (m, kl))) [x1, sx'] :: there :: known) (In (Ordered (sx', kl), oc)) end)
                   in by (closed_by sequents 10 [t, kl, ky] :: inside :: at_premise known (l, p) (t, ky) :: pair_set (kl, ky) :: known) (proves kl ky) end) end) known end] end

  (* a formula without class terms *)
  val nothing_new_v =
    let
      val hyps = [In (x, old), In (Ordered (Nil, x), qx)]
      val known = nil_list :: set_from old x :: code_set 5 [] :: List.map assume hyps @ name_sets
      val h = by (use (by known (In (x, old))) (values old_v [x]) :: known) (old_is x)
      val premise = from_tuple correct [Nil, x] (use (List.nth (List.map assume hyps, 1)) (values correct_v [Ordered (Nil, x)]) :: known)
      val lists_nil = by (closed_by translated_list 0 [] :: pair_set (Nil, Nil) :: known) (lists_match (Nil, Nil))
      val y1 = v "k.y1"
      val th = take "k.y1" (and_right (and_right h)) (fn e =>
        let val known = h :: e :: lists_nil :: known
            val y_there = by (values (by [premise] (every_translation (Nil, x))) [Nil, y1] :: known) (proves Nil y1)
        in by (values mp_law [Nil, y1, x] :: y_there :: learn (fo, n1, x, y1) (E4.code_is_set known fo :: known)) (proves Nil x) end)
    in close ["k.x"] (given hyps th) end

  (* ---- the classes for the variables, first those whose definitions use the others ---- *)
  val conditions = List.map statement (part_of_w :: List.concat (ListPair.map (fn (one, two) => [one, two]) (List.take (fixed, 4), reserved)) @
    List.drop (List.take (fixed, List.length fixed - 1), 4) @ [assume E4.no_class, ext, comp])
  val translation_class = Symbols.symbol "translation" ["u", "w", "fe", "fc", "fa", "n0", "n1", "n2"] (Clauses.Least clauses)
  val lists_class = Symbols.symbol "translatedlists" ["tx", "n1"] (Clauses.Least (translated_list_clauses (v "tx")))
  val x4 = v "k.x"
  fun without_f4 th =
    let val class = FormulasIn ex
        val law = statement f4_law
        val member = Q.replace [] (N.member (x4, class)) (Iff (In (x4, class), And (Set x4, And (Set x4, is_a fo x4))))
        val proved = generalisation "k.x" (discharge (Set x4) (by [member, assume (Set x4)] (Iff (In (x4, class), is_a fo x4))))
    in Laws.M.without [proved] (values (generalisation "f4" (discharge law th)) [class]) end
  val base4 = (u4, f4, nx, sx, old, ls4, oc4, th3)
  val for_all_classes =
    let
      val th = given conditions nothing_new_v
      val th = List.foldl (fn (m, th) => with_class m th) th (List.map meaning
        [("qx", Stage04Proofs base4, stage04_clauses base4), ("tl", lists_class [v "tx", n1], translated_list_clauses (v "tx")),
         ("tx", translation_class [u4, w, fe, fc, fa, n0, n1, n2], clauses)])
      val th = without_shapes th
      val th = List.foldl (fn (m, th) => with_class m th) th (List.map meaning
        [("oc4", Occurs (f4, ls4), occurs_clauses (f4, ls4)), ("ls4", Lists f4, list_clauses f4)])
      val th = without_f4 th
      val th = List.foldl (fn (m, th) => with_class m th) th (List.map meaning
        [("old", QFormulas u4, formula_clauses u4), ("sx", PutFor (u4, ex, nx), put_clauses (u4, ex, nx)),
         ("nx", AbsentFor (u4, ex), absent_clauses (u4, ex)), ("ex", Expressions u4, expression_clauses u4)])
      val th = given [statement stage03_in_stage01] th
    in for_basic_classes (with_class (meaning ("sq", Sequents base (ls, oc, s), sequent_clauses base (ls, oc, s))) th) end
  (* Stage03 proves only theorems of Stage01, by the theorems for Stage02 and Stage03 *)
  structure R = Replacement (structure Before = Before structure S = S val definitions = definitions)
  structure L = Leibniz (structure Before = Before structure S = S val definitions = definitions)
  val stage04_nothing_new =
    let
      val z = Ordered (Nil, v "k.x")
      val th = values (generalisation "th3" for_all_classes) [Stage03Theorems w s]
      fun premises 0 _ = [] | premises n (Implies (p, q)) = p :: premises (n - 1) q | premises _ _ = raise Fail "premises"
      val first :: hyps = premises (List.length conditions + 1) (S.statement th)
      val ext = assume (List.nth (hyps, List.length hyps - 2))
      val one = values L.stage03_to_stage02 [w, s]
      val one = values (use (Q.replace [] ext (hd (premises 1 (S.statement one)))) one) [z]
      val two = values R.stage02_to_stage01 [w, s, z]
      val both = by [one, two] (Implies (In (z, Stage03Theorems w s), In (z, Stage01Theorems w s)))
      val th = List.foldl (fn (h, th) => use (assume h) th) (use (Q.replace [] (generalisation "k.x" both) first) th) hyps
    in close ["u", "w", "s", "n0", "n1", "n2", "n3"] (given hyps th) end
end;
