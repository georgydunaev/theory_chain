(* theory_chain/SetTheory/leibniz.ML: the theorem that justifies Stage03 (2.9 in ../STEPS.txt), proved in Stage04. Load after
   replacement.ML. Untrusted: each step is made by S.

   The definitions are those of ../Stage00/workshop/equality/logic.ML. The proof on paper is in ../Stage03/THEOREM.md. *)
structure LeibnizNames =
struct
  local
    open Terms Names Symbols CodeNames QuantifierNames SequentNames ReplacementNames
    val v = Variable
    val (i, j, k, c, p, q, p', q', l) = (v "i", v "j", v "k", v "c", v "p", v "q", v "p'", v "q'", v "l")
    fun ins c ts = List.map (fn t => In (t, c)) ts
    fun all_of [p] = p | all_of (p :: ps) = And (p, all_of ps) | all_of [] = Not False
    fun clause xs side premises result : Clauses.clause = {variables = xs, side = all_of side, premises = premises, result = result}
    fun differ (s, t) = Not (Equal (s, t))
  in
    (* the code of (i = j), with the bound variable k: (all k ((k in i) iff (k in j))) *)
    fun Both (p, q) = Negation (To (To (p, q), Negation (To (q, p))))
    fun Same k (i, j) = All (k, Both (Member (k, i), Member (k, j)))
    (* (i, (j, (x, y))): y is x with some free occurrences of the variable i replaced by the variable j. No replaced occurrence is
       inside (all i ...) or (all j ...) *)
    fun exchanged_clauses (w, f) =
      let fun rule xs side premises (x, y) =
            clause (["i", "j"] @ xs) (ins w [i, j] @ side) (List.map (fn (x, y) => Quadruple (i, j, x, y)) premises) (Quadruple (i, j, x, y))
      in [rule ["p"] (ins f [p]) [] (p, p),
          rule ["c"] (ins w [c]) [] (Member (i, c), Member (j, c)),
          rule ["c"] (ins w [c]) [] (Member (c, i), Member (c, j)),
          rule [] [] [] (Member (i, i), Member (j, j)),
          rule ["p", "q", "p'", "q'"] (ins f [p, q, p', q']) [(p, p'), (q, q')] (To (p, q), To (p', q')),
          rule ["c", "p", "p'"] (ins w [c] @ [differ (c, i), differ (c, j)] @ ins f [p, p']) [(p, p')] (All (c, p), All (c, p'))] end
    (* (l, x): x is provable from the assumptions in the list l, by the rules in ../Stage03/kernel.ML. le: the class for exchanged *)
    fun stage03_clauses (w, f, nf, ff, su) (ls, oc, re, le, s) =
      stage02_clauses (w, f, nf, ff, su) (ls, oc, re, s) @
      [clause ["l", "i", "j", "k", "p", "p'"] (ins ls [l] @ ins w [i, j, k] @ [differ (k, i), differ (k, j)] @ ins f [p, p'] @
         [In (Quadruple (i, j, p, p'), le)]) [] (Ordered (l, To (Same k (i, j), To (p, p'))))]
    (* the axiom of extensionality, for all variables: ((i = j) -> ((i in c) -> (j in c))) is in the class sq, for the empty list *)
    fun extensional (w, sq) =
      List.foldr Forall (Implies (all_of (ins w [i, j, c, k] @ [differ (k, i), differ (k, j)]),
        In (Ordered (Nil, To (Same k (i, j), To (Member (i, c), Member (j, c)))), sq))) ["i", "j", "c", "k"]
    local
      val names = ["w", "f", "nf", "ff", "su", "ls", "oc", "re", "le", "s"]
      val [w, f, nf, ff, su, ls, oc, re, le, s] = List.map v names
      val exchanged = symbol "exchanged" ["w", "f"] (Clauses.Least (exchanged_clauses (w, f)))
      val stage03 = symbol "stage03" names (Clauses.Least (stage03_clauses (w, f, nf, ff, su) (ls, oc, re, le, s)))
    in
      fun Exchanged (w, f) = exchanged [w, f]
      fun Stage03Proofs (w, f, nf, ff, su) (ls, oc, re, le, s) = stage03 [w, f, nf, ff, su, ls, oc, re, le, s]
    end
    (* for the formulas with variables from w *)
    fun Stage03Theorems w s =
      let val f = QFormulas w
      in Stage03Proofs (w, f, NotFree w, FreeFor (w, f, NotFree w), Substitution (w, f))
           (Lists f, Occurs (f, Lists f), ReplacedIn w, Exchanged (w, f), s) end
  end
end;

(* laws of the coded Stage01 about (i = j), and other laws that the next file uses too. Not sealed *)
functor LeibnizLaws (structure Before : STAGE03 structure S : STAGE04 where type stage03 = Before.theorem
                     val definitions : Kernel.theorem list) =
struct
  structure M = Natural (structure Before = Before structure S = S val definitions = definitions)
  open Terms S M.H.Tools.Rules M Names M.H QuantifierNames SequentNames ReplacementNames LeibnizNames
  val (re, le, st, th3) = (v "re", v "le", v "st", v "th")
  val (k, c, p', q') = (v "k", v "c", v "p'", v "q'")
  val sequents = I.assumed sq (sequent_clauses base (ls, oc, s))
  val lists = I.assumed ls (list_clauses f)
  val occurs = I.assumed oc (occurs_clauses (f, ls))
  val ext = assume (extensional (w, sq))
  fun differ (s, t) = Not (Equal (s, t))
  fun part name ts = codes_law name ts

  (* ---- the empty list, and the list with one formula ---- *)
  val nil_list = by [closed_by lists 0 [], code_set 5 []] (In (Nil, ls))
  fun cons_in known (p, l) = by (closed_by lists 1 [p, l] :: code_set 6 [p, l] :: sets_of [p, l] @ known) (In (Cons (p, l), ls))
  (* each formula x that occurs in cons (p, l) is p, or occurs in l *)
  val occurring_in_cons =
    let
      val (p'', q'', l'') = (v "p'", v "q'", v "l'")
      val goal = Or (Equal (x, p), In (Ordered (x, l), oc))
      val known = List.map assume [Set x, Set p, Set l] @ [code_set 6 [p, l]]
      val th = I.by_cases occurs (occurs_clauses (f, ls)) (Ordered (x, Cons (p, l))) goal (fn n => fn h =>
        let
          val first = if n = 0 then p'' else q''
          val known = h :: code_set 6 [first, l''] :: sets_of [p'', q'', l''] @ known
          val pairs = by (pair_parts (x, Cons (p, l)) (p'', Cons (first, l'')) :: known) (And (Equal (x, p''), Equal (Cons (p, l), Cons (first, l''))))
          val parts = by (part "cons" [p, l, first, l''] :: pairs :: known) (And (Equal (p, first), Equal (l, l'')))
        in
          if n = 0 then or_left (Q.transitive (and_left pairs) (Q.symmetric (and_left parts))) (In (Ordered (x, l), oc))
          else or_right (Equal (x, p)) (Q.replace [Q.symmetric (and_left pairs), Q.symmetric (and_right parts)]
                 (by [h] (In (Ordered (p'', l''), oc))) (In (Ordered (x, l), oc)))
        end)
    in close ["k.x", "p", "l"] (given [Set x, Set p, Set l] th) end
  val nothing_in_nil =
    let
      val known = [assume (Set x), code_set 5 []]
      val th = I.by_cases occurs (occurs_clauses (f, ls)) (Ordered (x, Nil)) False (fn n => fn h =>
        let val (first, l') = (v (if n = 0 then "p'" else "q'"), v "l'")
        in by (h :: code_set 6 [first, l'] :: part "nil and cons" [first, l'] :: pair_parts (x, Nil) (p', Cons (first, l')) ::
               sets_of [first, p', l'] @ known) False end)
    in close ["k.x"] (given [Set x] th) end
  val sx = v "seq.x"
  (* what is provable from the empty list is provable from each list l *)
  fun from_nil known l c th =
    let
      val inside = generalisation "seq.x" (given [In (sx, f), In (Ordered (sx, Nil), oc)] (by
        [values nothing_in_nil [sx], set_from f sx, assume (In (sx, f)), assume (In (Ordered (sx, Nil), oc))] (In (Ordered (sx, l), oc))))
    in by (closed_by sequents 10 [Nil, l, term c] :: nil_list :: inside :: th :: formula known c :: pair_set (l, term c) :: sets_of [l] @
           set_of (formula known c) :: known) (proves l (term c)) end

  (* ---- laws for variables in place of the formulas. The code of (i = j) is a large term: so it is put into them at the end ---- *)
  fun law xs hyps proof = close xs (given hyps (proof (List.map assume hyps)))
  val (z, d, e, d', e', u, u') = (v "k.z", v "k.d", v "k.e", v "k.d'", v "k.e'", v "k.u", v "k.u'")
  fun negation c = T (c, B)
  fun both (c, d) = negation (T (T (c, d), negation (T (d, c))))
  fun two th = (and_left th, and_right th)
  (* t' is t[z/k], and z is free for k in t *)
  fun put (z, k) (t, t') = And (In (Triple (z, k, t), ff), In (Quadruple (z, k, t, t'), su))
  val put_bottom = law ["k.z", "k"] [In (z, w), In (k, w)] (fn known =>
    by (closed_by free_for_class 0 [z, k] :: closed_by substitution 0 [z, k] :: set_of bottom_in :: tuple_sets [z, k, Bottom] @
        tuple_sets [z, k, Bottom, Bottom] @ sets_of [z, k] @ known) (put (z, k) (Bottom, Bottom)))
  val put_to = law ["k.z", "k", "k.d", "k.e", "k.d'", "k.e'"]
    ([In (z, w), In (k, w)] @ List.map (fn t => In (t, f)) [d, e, d', e'] @ [put (z, k) (d, d'), put (z, k) (e, e')]) (fn known =>
      let val (t, t') = (To (d, e), To (d', e'))
      in by (closed_by free_for_class 2 [z, k, d, e] :: closed_by substitution 2 [z, k, d, e, d', e'] ::
             set_of (formula known (T (V d, V e))) :: set_of (formula known (T (V d', V e'))) :: tuple_sets [z, k, t] @
             tuple_sets [z, k, t, t'] @ sets_of [z, k] @ known) (put (z, k) (t, t')) end)
  (* the same for ((d -> e) and (e -> d)) *)
  val put_both = law ["k.z", "k", "k.d", "k.e", "k.d'", "k.e'"]
    ([In (z, w), In (k, w)] @ List.map (fn t => In (t, f)) [d, e, d', e'] @ [put (z, k) (d, d'), put (z, k) (e, e')]) (fn known =>
      let
        fun go c =
          case c of
            V t => if t = d then (V d', by known (put (z, k) (d, d'))) else (V e', by known (put (z, k) (e, e')))
          | B => (B, by (values put_bottom [z, k] :: known) (put (z, k) (Bottom, Bottom)))
          | T (c1, c2) =>
              let val ((c1', one), (c2', two)) = (go c1, go c2)
              in (T (c1', c2'), by (values put_to (z :: k :: List.map term [c1, c2, c1', c2']) :: one :: two ::
                   List.map (formula known) [c1, c2, c1', c2'] @ known) (put (z, k) (term c, To (term c1', term c2')))) end
          | A _ => raise Fail "put_both"
      in #2 (go (both (V d, V e))) end)
  fun logic l known = at_list (#closed sequents) l known
  val at_l = In (l, ls)
  (* from ((d -> e) and (e -> d)): both parts, and back *)
  val split_both = law ["l", "k.d", "k.e"] [at_l, In (d, f), In (e, f), proves l (term (both (V d, V e)))] (fn known =>
    let val (one, two) = #halves (logic l known) (T (V d, V e), T (V e, V d)) (List.last known) in and_intro one two end)
  val join_both = law ["l", "k.d", "k.e"] [at_l, In (d, f), In (e, f), proves l (To (d, e)), proves l (To (e, d))] (fn known =>
    #both (logic l known) (T (V d, V e), T (V e, V d)) (by known (proves l (To (d, e)))) (by known (proves l (To (e, d)))))
  (* from (all k u): u[z/k] *)
  val instance = law ["l", "k.z", "k", "k.u", "k.u'"]
    [at_l, In (z, w), In (k, w), In (u, f), In (u', f), put (z, k) (u, u'), proves l (All (k, u))] (fn known =>
      #mp (logic l known) (A (k, V u), V u') (List.last known)
        (#rule (logic l known) 5 [k, z, u, u'] (T (A (k, V u), V u')) (formula known (A (k, V u)) :: known)))
  val general = law ["l", "k", "k.u"] [at_l, In (k, w), In (u, f), free_in_none (f, oc, nf) (k, l), proves l u] (fn known =>
    #rule (logic l known) 7 [k, u] (A (k, V u)) known)
  (* the list with the one formula u: it is a list, and u is provable from it *)
  val one_list = law ["k.u"] [In (u, f)] (fn known =>
    let
      val m = Cons (u, Nil)
      val known = cons_in (nil_list :: known) (u, Nil) :: known @ sets_of [u, m]
      val occ = by (closed_by occurs 0 [u, Nil] :: pair_set (u, m) :: nil_list :: known) (In (Ordered (u, m), oc))
    in and_intro (by known (In (m, ls))) (by (closed_by sequents 6 [m, u] :: occ :: pair_set (m, u) :: known) (proves m u)) end)
  (* z is free in no formula of this list, if it is not free in u *)
  val none_free = law ["k.z", "k.u"] [In (u, f), In (Ordered (z, u), nf)] (fn known =>
    let
      val inner = [In (sx, f), In (Ordered (sx, Cons (u, Nil)), oc)]
      val equal = by (values occurring_in_cons [sx, u, Nil] :: values nothing_in_nil [sx] :: code_set 5 [] :: sets_of [sx, u] @
                      List.map assume inner @ known) (Equal (sx, u))
    in generalisation "seq.x" (given inner (Q.replace [Q.symmetric equal] (List.last known) (In (Ordered (z, sx), nf)))) end)
  (* if u is provable from the list with the formula d, then (d -> u) is provable from each list *)
  val discharged = law ["l", "k.d", "k.u"] [at_l, In (d, f), In (u, f), proves (Cons (d, Nil)) u] (fn known =>
    let val c = T (V d, V u)
        val at_nil = by (closed_by sequents 9 [Nil, d, u] :: nil_list :: pair_set (Nil, term c) :: code_set 5 [] ::
                         set_of (formula known c) :: known) (proves Nil (term c))
    in from_nil known l c at_nil end)
  (* from u, and (u -> (d -> e)) without assumptions: (d -> e) *)
  val by_axiom = law ["l", "k.u", "k.d", "k.e"] [at_l, In (u, f), In (d, f), In (e, f), proves Nil (To (u, To (d, e))), proves l u] (fn known =>
    let val c = T (V u, T (V d, V e))
    in #mp (logic l known) (V u, T (V d, V e)) (List.last known) (from_nil known l c (by known (proves Nil (term c)))) end)
  (* not free in ((d -> e) and (e -> d)) *)
  val not_free_both = law ["k.z", "k.d", "k.e"] [In (z, w), In (d, f), In (e, f), In (Ordered (z, d), nf), In (Ordered (z, e), nf)] (fn known =>
    let
      fun go c =
        let val goal = In (Ordered (z, term c), nf)
        in case c of
             V _ => by known goal
           | B => by (closed_by not_free 0 [z] :: pair_set (z, Bottom) :: set_of bottom_in :: sets_of [z] @ known) goal
           | T (c1, c2) => by (closed_by not_free 2 [z, term c1, term c2] :: go c1 :: go c2 :: formula known c1 :: formula known c2 ::
                               pair_set (z, term c) :: set_of (formula known c) :: sets_of [z] @ known) goal
           | A _ => raise Fail "not_free_both"
        end
    in go (both (V d, V e)) end)
  val not_free_all = law ["k.z", "k", "k.u"] [In (z, w), In (k, w), In (u, f), In (Ordered (z, u), nf)] (fn known =>
    let val c = A (k, V u)
    in by (closed_by not_free 4 [z, k, u] :: pair_set (z, term c) :: set_of (formula known c) :: sets_of [z] @ known) (In (Ordered (z, term c), nf)) end)

  (* ---- the list with the one formula (i = j) ---- *)
  fun member (s, t) = V (Member (s, t))
  fun member_in known (s, t) =
    by (closed_by formulas 1 [s, t] :: code_set 3 [s, t] :: sets_of [s, t] @ known) (In (Member (s, t), f))
  fun inside k (i, j) = Both (Member (k, i), Member (k, j))
  val variables_here = [In (k, w), In (i, w), In (j, w), differ (k, i), differ (k, j)]
  fun two_ways l (s, t) = And (proves l (To (s, t)), proves l (To (t, s)))
  (* three properties of a list m, for the variables i and j: each variable c is in i iff it is in j; i is in c iff j is; c is
     free in no formula, if it is neither i nor j *)
  fun right m (i, j) = Forall ("k.c", Implies (In (v "k.c", w), two_ways m (Member (v "k.c", i), Member (v "k.c", j))))
  fun left m (i, j) = Forall ("k.c", Implies (In (v "k.c", w), two_ways m (Member (i, v "k.c"), Member (j, v "k.c"))))
  fun others m (i, j) = Forall ("k.c", chain [In (v "k.c", w), differ (v "k.c", i), differ (v "k.c", j)] (free_in_none (f, oc, nf) (v "k.c", m)))
  val kc = v "k.c"
  (* each property is proved for a formula u with the premise that u is ... (i = j) *)
  fun turned_all ts = List.concat (List.map (fn s => List.map (fn t => discharge (Equal (s, t)) (Q.symmetric (assume (Equal (s, t))))) ts) ts)
  val put_member = law ["k", "i", "j", "k.c"] (variables_here @ [In (kc, w)]) (fn known =>
    let
      val known = Q.reflexive k :: Q.reflexive kc :: Q.reflexive i :: Q.reflexive j :: turned_all [k, i, j] @ known
      fun one side =
        let val (t, t') = (Member (k, side), Member (kc, side))
        in by (closed_by free_for_class 1 [kc, k, k, side] :: closed_by substitution 1 [kc, k, k, side, kc, side] ::
               set_of (member_in known (k, side)) :: set_of (member_in known (kc, side)) :: tuple_sets [kc, k, t] @ tuple_sets [kc, k, t, t'] @
               sets_of [kc, k] @ known) (put (kc, k) (t, t')) end
      val members = List.map (member_in known) [(k, i), (k, j), (kc, i), (kc, j)]
    in by (values put_both [kc, k, Member (k, i), Member (k, j), Member (kc, i), Member (kc, j)] :: one i :: one j :: members @ known)
         (put (kc, k) (inside k (i, j), inside kc (i, j))) end)
  val inside_in = law ["k", "i", "j"] [In (k, w), In (i, w), In (j, w)] (fn known =>
    formula (member_in known (k, i) :: member_in known (k, j) :: known) (both (member (k, i), member (k, j))))
  (* from (all k ((k in i) iff (k in j))) in a list m: the property right *)
  val right_law = law ["k", "i", "j", "m"] (variables_here @ [In (m, ls), proves m (Same k (i, j))]) (fn known =>
    generalisation "k.c" (discharge (In (kc, w)) (
      let
        val known = assume (In (kc, w)) :: known
        val th = by (values instance [m, kc, k, inside k (i, j), inside kc (i, j)] :: values put_member [k, i, j, kc] ::
                     values inside_in [k, i, j] :: values inside_in [kc, i, j] :: known) (proves m (inside kc (i, j)))
      in by (values split_both [m, Member (kc, i), Member (kc, j)] :: th :: member_in known (kc, i) :: member_in known (kc, j) :: known)
           (two_ways m (Member (kc, i), Member (kc, j))) end)))
  (* from right: (j = i), if k is free in no formula of m *)
  val turned_law = law ["k", "i", "j", "m"] (variables_here @ [In (m, ls), right m (i, j), free_in_none (f, oc, nf) (k, m)]) (fn known =>
    let
      val h = values (by known (right m (i, j))) [k]
      val th = by (values join_both [m, Member (k, j), Member (k, i)] :: h :: member_in known (k, i) :: member_in known (k, j) :: known)
                 (proves m (inside k (j, i)))
    in by (values general [m, k, inside k (j, i)] :: th :: values inside_in [k, j, i] :: known) (proves m (Same k (j, i))) end)
  (* from (i = j) and (j = i), by extensionality: the property left *)
  val left_law = law ["k", "i", "j", "m"] (variables_here @ [In (m, ls), proves m (Same k (i, j)), proves m (Same k (j, i))]) (fn known =>
    generalisation "k.c" (discharge (In (kc, w)) (
      let
        val known = assume (In (kc, w)) :: known
        val known = member_in known (i, kc) :: member_in known (j, kc) :: known
        fun one (i, j) = by (values by_axiom [m, Same k (i, j), Member (i, kc), Member (j, kc)] :: values ext [i, j, kc, k] ::
          formula (values inside_in [k, i, j] :: by (values inside_in [k, i, j] :: known) (In (inside k (i, j), f)) :: known) (A (k, V (inside k (i, j)))) ::
          known) (proves m (To (Member (i, kc), Member (j, kc))))
      in and_intro (one (i, j)) (one (j, i)) end)))
  (* the variable c is not free in (i = j) *)
  val not_free_law = law ["k", "i", "j", "k.c"] (variables_here @ [In (kc, w), Or (Equal (kc, k), And (differ (kc, i), differ (kc, j)))]) (fn known =>
    let
      val u = inside k (i, j)
      val u_in = by (values inside_in [k, i, j] :: known) (In (u, f))
      val whole = In (Ordered (kc, All (k, u)), nf)
      val e = Equal (kc, k)
      val bound = discharge e (Q.replace [Q.symmetric (assume e)] (bound_not_free (formula (u_in :: known) (A (k, V u)) :: u_in :: known) (k, u)) whole)
      val more = assume (Not e) :: turned_all [kc, k, i, j] @ known
      fun one side = by (closed_by not_free 1 [kc, k, side] :: pair_set (kc, Member (k, side)) :: set_of (member_in known (k, side)) ::
        sets_of [kc] @ more) (In (Ordered (kc, Member (k, side)), nf))
      val th = by (values not_free_both [kc, Member (k, i), Member (k, j)] :: one i :: one j :: member_in known (k, i) :: member_in known (k, j) :: known)
                 (In (Ordered (kc, u), nf))
      val other = discharge (Not e) (by (values not_free_all [kc, k, u] :: th :: u_in :: known) whole)
    in by [bound, other] whole end)
end;

functor Leibniz (structure Before : STAGE03 structure S : STAGE04 where type stage03 = Before.theorem
                 val definitions : Kernel.theorem list) :
sig
  (* w, s: if Stage01 proves extensionality without assumptions, for all variables, then: for all i, j, x, y, k, l, if
     (i, j, x, y) is in Exchanged, and k is a variable other than i and j, and l is a list, then Stage01 proves
     ((i = j) -> (x -> y)) from l *)
  val equal_variables : S.theorem
  (* w, s: with the same premise, the theorems of Stage03 are theorems of Stage02 *)
  val stage03_to_stage02 : S.theorem
end =
struct
  structure Laws = LeibnizLaws (structure Before = Before structure S = S val definitions = definitions)
  open Terms S Laws.M.H.Tools.Rules Laws.M Names Laws.M.H QuantifierNames SequentNames ReplacementNames LeibnizNames Laws
  val exchanged = I.assumed le (exchanged_clauses (w, f))
  val stage02 = I.assumed st (stage02_clauses base (ls, oc, re, s))
  val stage03 = I.assumed th3 (stage03_clauses base (ls, oc, re, le, s))

  (* ---- the induction over Exchanged ---- *)
  fun both_ways ts =
    case ts of
      [i, j, x, y] => Forall ("m", chain [In (m, ls), right m (i, j), left m (i, j), others m (i, j)] (two_ways m (x, y)))
    | _ => raise Fail "both_ways"
  val exchanged_v =
    let
      val hyps = [In (m, ls), right m (i, j), left m (i, j), others m (i, j)]
      val here = List.map assume hyps
      val [_, at_right, at_left, at_others] = here
      fun step premises (c, d) members proof known =
        let
          val premises = List.map (fn (x, y) => by (values (from_tuple both_ways [i, j, x, y] known) [m] :: here) (two_ways m (x, y))) premises
          val more = List.map (member_in known) members @ known
          val (one, two) = proof (premises @ here @ more) (logic m (here @ more))
          val th = generalisation "m" (given hyps (and_intro one two))
          val sets = set_of (formula more c) :: set_of (formula more d) :: sets_of [i, j] @ known
        in to_tuple both_ways [i, j, term c, term d] sets th end
      fun way known (c, d) = by known (proves m (To (term c, term d)))
      val (cp, cq, cp', cq') = (V p, V q, V p', V q')
      fun right_at known z = two (by (values at_right [z] :: known) (two_ways m (Member (z, i), Member (z, j))))
      fun left_at known z = two (by (values at_left [z] :: known) (two_ways m (Member (i, z), Member (j, z))))
    in over_tuples [i, j, x, y] exchanged both_ways
      [step [] (cp, cp) [] (fn _ => fn logic => let val th = #identity logic cp in (th, th) end),
       step [] (member (i, c), member (j, c)) [(i, c), (j, c)] (fn known => fn _ => left_at known c),
       step [] (member (c, i), member (c, j)) [(c, i), (c, j)] (fn known => fn _ => right_at known c),
       step [] (member (i, i), member (j, j)) [(i, i), (j, i), (j, j)] (fn known => fn logic =>
         let val ((one, one'), (two, two')) = (left_at known i, right_at known j)
             val (a, b, c) = (member (i, i), member (j, i), member (j, j))
         in (#follow logic (a, b, c) one two, #follow logic (c, b, a) two' one') end),
       step [(p, p'), (q, q')] (T (cp, cq), T (cp', cq')) [] (fn known => fn logic =>
         (#composed logic (cp, cq) (cp', cq') (way known (cp', cp)) (way known (cq, cq')),
          #composed logic (cp', cq') (cp, cq) (way known (cp, cp')) (way known (cq', cq)))),
       step [(p, p')] (A (c, cp), A (c, cp')) [] (fn known => fn _ =>
         let
           val none = by (values at_others [c] :: known) (free_in_none (f, oc, nf) (c, m))
           fun moved (d, e) = all_monotone (#closed sequents) m (none :: known) c (d, e) (way known (d, e))
         in (moved (cp, cp'), moved (cp', cp)) end)] end

  (* i, j, p, p', k, l: ((i = j) -> (p -> p')) is provable from l *)
  val equal_v =
    let
      val found = In (Quadruple (i, j, p, p'), le)
      val hyps = [found] @ variables_here @ [In (p, f), In (p', f), In (l, ls)]
      val known = List.map assume hyps
      val s = Same k (i, j)
      val inside_in_f = by (values inside_in [k, i, j] :: known) (In (inside k (i, j), f))
      val s_in = formula (inside_in_f :: known) (A (k, V (inside k (i, j))))
      val one = Cons (s, Nil)
      val here = by [values one_list [s], s_in] (And (In (one, ls), proves one s))
      fun none_at known t = by (values none_free [t, s] :: values not_free_law [k, i, j, t] :: s_in :: Q.reflexive t :: known)
                              (free_in_none (f, oc, nf) (t, one))
      val others_here =
        let val inner = [In (kc, w), differ (kc, i), differ (kc, j)]
        in generalisation "k.c" (given inner (none_at (List.map assume inner @ known) kc)) end
      val right_here = by (values right_law [k, i, j, one] :: here :: known) (right one (i, j))
      val turned = by (values turned_law [k, i, j, one] :: right_here :: none_at known k :: here :: known) (proves one (Same k (j, i)))
      val left_here = by (values left_law [k, i, j, one] :: turned :: here :: known) (left one (i, j))
      val inside = from_tuple both_ways [i, j, p, p'] (use (assume found) (values exchanged_v [Quadruple (i, j, p, p')]) :: known)
      val th = by (values inside [one] :: here :: right_here :: left_here :: others_here :: known) (proves one (To (p, p')))
    in close ["i", "j", "p", "p'", "k", "l"] (given hyps
         (by (values discharged [l, s, To (p, p')] :: th :: s_in :: formula known (T (V p, V p')) :: known) (proves l (To (s, To (p, p')))))) end
  val in_stage02 = inclusion sequents st (List.take (#closed stage02, 11)) []
  val stage03_v = inclusion stage03 st (#closed stage02)
    [fn known =>
       let val z = Ordered (l, To (Same k (i, j), To (p, p')))
       in by (values in_stage02 [z] :: values equal_v [i, j, p, p', k, l] :: known) (In (z, st)) end]

  (* ---- the classes for the variables ---- *)
  fun for_classes ws classes th = close ws (for_basic_classes (List.foldl (fn (m, th) => with_class m th) th classes))
  val sequents_here = meaning ("sq", Sequents base (ls, oc, s), sequent_clauses base (ls, oc, s))
  val exchanged_here = meaning ("le", Exchanged (w, f), exchanged_clauses (w, f))
  val relation_here = meaning ("re", Replaced (w, f, nf) (ls, oc), replaced_clauses (w, f, nf) (ls, oc))
  val stage02_here = meaning ("st", Stage02Proofs base (ls, oc, re, s), stage02_clauses base (ls, oc, re, s))
  val stage03_here = meaning ("th", Stage03Proofs base (ls, oc, re, le, s), stage03_clauses base (ls, oc, re, le, s))
  val hyp = extensional (w, sq)
  val equal_variables = for_classes ["w", "s"] [sequents_here, exchanged_here] (discharge hyp equal_v)
  val stage03_to_stage02 = for_classes ["w", "s"] [stage03_here, stage02_here, sequents_here, relation_here, exchanged_here] (discharge hyp stage03_v)
end;
