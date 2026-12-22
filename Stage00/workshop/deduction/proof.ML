(* theory_chain/Stage00/workshop/deduction/proof.ML: every proof in Stage01 becomes a proof in Stage00. Load after
   logic.ML. Untrusted: BASE checks each theorem.

   Below, (l => x) means the formula y with Im (l, x, y): x with the assumptions in l as premises. *)
structure Proof =
struct
  local
    open BaseLanguage BasePairs BaseInference Inductive Logic
    structure D = BaseTrees
    fun pr u = Meta ("Pr", [code u])
    fun fm u = Meta ("Fm", [code u])
    fun im l x y = Meta ("Im", [code l, code x, code y])
    val oc = occurs_in
    fun logic facts = Hilbert.logic Pr Fm facts
    val (x', y', u', v') = (P "x'", P "y'", P "u'", P "v'")
    fun parts th = D.conjE1 th :: (parts (D.conjE2 th) handle _ => [D.conjE2 th])
    (* the step of an induction gets the arguments of the clause as codes *)
    fun by_induction r phi step = induct r [] (phi o List.map Var) (fn name => step name (#args (find_rule r name)))
    fun im_nil facts x = mps (use_rule Im "nil" [] [code x]) [form Fm facts x]
    fun im_cons facts (a, l, x, y) th =
      mps (use_rule Im "cons" [] (List.map code [a, l, x, y])) [form Fm facts a, form Ls facts l, form Fm facts x, form Fm facts y, th]
    fun oc_here facts a l = mps (use_rule Oc "here" [] [code a, code l]) [form Fm facts a, form Ls facts l]
    fun oc_later facts a b l th =
      mps (use_rule Oc "later" [] [code a, code b, code l]) [form Fm facts a, form Fm facts b, form Ls facts l, th]
  in
    (* ---- the arguments of the relations are codes of formulas and of lists ---- *)
    val occurring_is_formula = lemma (by_induction Oc (fn [x, l] => fm x | _ => raise Empty)
      (fn _ => fn _ => fn facts => fn _ => find_fact facts (fm p)))
    val result_is_formula = lemma (by_induction Im (fn [l, x, y] => conj (Meta ("Ls", [code l])) (conj (fm x) (fm y)) | _ => raise Empty)
      (fn _ => fn [l, x, y] => (fn facts => fn _ => D.conjI (form Ls facts l) (D.conjI (form Fm facts x) (form Fm facts y))) | _ => raise Empty))
    fun learn th facts = case D.concl th of
        Meta ("Im", ts) => th :: parts (mps (at ts result_is_formula) [th]) @ facts
      | Meta ("Oc", ts) => th :: mps (at ts occurring_is_formula) [th] :: facts
      | _ => th :: facts
    val provable_is_formula = lemma (by_induction Sq (fn [_, x] => fm x | _ => raise Empty)
      (fn _ => fn [_, x] => (fn facts => fn _ => form Fm facts x) | _ => raise Empty))

    (* th: all x'. x' in Cons (a, l) --> g x'.  The same for l *)
    fun for_tail facts (a, l) g th =
      D.allI "x'" (discharge (oc x' l) (fn h =>
        let val facts = learn h facts in mps (at [v "x'"] th) [oc_later facts x' a l h] end))

    (* ---- (l => x) exists for every list l of formulas and every formula x ---- *)
    val implication_exists = lemma (by_induction Ls (fn [l] => all "x'" (Imp (fm x', ex "y'" (im l x' y'))) | _ => raise Empty)
      (fn _ => fn [l1] => (fn facts => fn hyps => D.allI "x'" (discharge (fm x') (fn hx =>
        let
          val facts = hx :: facts
          fun give y th = D.exI "y'" (im l1 x' y') (code y) th
        in case hyps of
             [h] => obtain (mps (at [code (To (p, x'))] h) [form Fm facts (To (p, x'))]) (fn (y, hy) =>
               give (Var y) (im_cons (learn hy facts) (p, l, x', Var y) hy))
           | _ => give x' (im_nil facts x') end))) | _ => raise Empty))

    (* ---- if x is provable, then (l => x) is ---- *)
    val lift = lemma (by_induction Im (fn [_, x, y] => Imp (pr x, pr y) | _ => raise Empty)
      (fn _ => fn [_, x, _] => (fn facts => fn hyps => discharge (pr x) (fn hx =>
        let val {k, mp, ...} = logic facts
        in case hyps of [h] => mps h [#2 (mp (k x p) (x, hx))] | _ => hx end)) | _ => raise Empty))

    (* ---- if a is in l and (a -> x) is provable, then (l => x) is ---- *)
    val use_element = lemma (by_induction Im
      (fn [l, x, y] => all "u'" (Imp (oc u' l, Imp (pr (To (u', x)), pr y))) | _ => raise Empty)
      (fn _ => fn [l1, x, y] => (fn facts => fn hyps => D.allI "u'" (discharge (oc u' l1) (fn ho => discharge (pr (To (u', x))) (fn hu =>
        let val facts = hu :: learn ho facts in
          cases Oc [] [u', l1] facts ho (pr y) (fn name => fn prems => fn left =>
            case (name, left) of
              ("here", (_, _, e) :: _) =>       (* e: p = u' *)
                let val th = rewrite "m!" (pr (To (P "m!", x))) (sym e) hu
                in mps (at [code l, code (To (p, x)), code y] lift) [find_fact facts (im l (To (p, x)) y), th] end
            | _ =>
                let val {k, s = _, mp, run, lam, given, ...} = logic facts
                    val th = run (lam (1, u') (Hilbert.Ap (Hilbert.Step (k x p), Hilbert.Ap (given (To (u', x)), Hilbert.Assumed (1, u')))))
                in mps (at [v "u'"] (hd hyps)) [find_fact prems (oc u' l), #2 th] end) end)))) | _ => raise Empty))
    fun assumption facts (l, x, y) him ho =      (* x in l:  (l => x) is provable *)
      mps (at [code x] (mps (at [code l, code x, code y] use_element) [him])) [ho, #2 (#identity (logic facts) x)]

    (* ---- if (u -> (v -> x)) is provable, then ((l => u) -> ((l => v) -> (l => x))) is ---- *)
    fun three_parts l u v y = ex "a'" (ex "b'" (conjs [im l u (P "a'"), im l v (P "b'"), pr (To (P "a'", To (P "b'", y)))]))
    fun give_three l u v y (a, b) ths =
      let val whole = three_parts l u v y
          val inner = ex "b'" (conjs [im l u a, im l v (P "b'"), pr (To (a, To (P "b'", y)))])
      in D.exI "a'" (ex_body' "a'" whole) (code a) (D.exI "b'" (ex_body' "b'" inner) (code b) (conjs_intro ths)) end
    and ex_body' x p = instantiate (v x) (ex_body p)
    fun take_three th k = obtain th (fn (a, th) => obtain th (fn (b, th) =>
      case split_conj 3 th of [h1, h2, h3] => k (Var a, Var b, h1, h2, h3) | _ => raise Empty))
    val distribute = lemma (by_induction Im
      (fn [l, x, y] => alls ["u'", "v'"] (imps [fm u', fm v', pr (To (u', To (v', x)))] (three_parts l u' v' y)) | _ => raise Empty)
      (fn _ => fn [l1, x, y] => (fn facts => fn hyps =>
        let
          val hs = [fm u', fm v', pr (To (u', To (v', x)))]
          val facts = List.map D.assume hs @ facts
          val {run, lam, given, ...} = logic facts
        in generalise ["u'", "v'"] hs (case hyps of
             [h] =>
               let
                 open Hilbert
                 val (pu, pv) = (To (p, u'), To (p, v'))
                 val (hu, hv, hp) = (Assumed (1, pu), Assumed (2, pv), Assumed (3, p))
                 val th = run (lam (1, pu) (lam (2, pv) (lam (3, p) (Ap (Ap (given (To (u', To (v', x))), Ap (hu, hp)), Ap (hv, hp))))))
               in take_three (mps (at [code pu, code pv] h) [form Fm facts pu, form Fm facts pv, #2 th]) (fn (a, b, h1, h2, h3) =>
                    let val facts = learn h1 (learn h2 facts)
                    in give_three l1 u' v' y (a, b) [im_cons facts (p, l, u', a) h1, im_cons facts (p, l, v', b) h2, h3] end) end
           | _ => give_three l1 u' v' y (u', v') [im_nil facts u', im_nil facts v', find_fact facts (List.nth (hs, 2))]) end) | _ => raise Empty))
    (* him: y is (l => q). k gets a, b with a = (l => (p -> q)), b = (l => p), and (a -> (b -> y)) *)
    fun split_mp facts (l, p, q, y) him k =
      take_three (mps (at [code (To (p, q)), code p] (mps (at [code l, code q, code y] distribute) [him]))
        [form Fm facts (To (p, q)), form Fm facts p, #2 (#identity (logic facts) (To (p, q)))])
        (fn (a, b, h1, h2, h3) => k (learn h1 (learn h2 facts), a, b, h1, h2, h3))

    (* ---- if ((all i u) -> x) is provable and i is not free in l, then ((all i (l => u)) -> (l => x)) is ---- *)
    val i = v "i"
    fun two_parts l u y = ex "a'" (conj (im l u (P "a'")) (pr (To (Forall (i, P "a'"), y))))
    fun give_two l u y a ths = D.exI "a'" (ex_body' "a'" (two_parts l u y)) (code a) (conjs_intro ths)
    val under_quantifier = lemma (D.allI "i" (by_induction Im
      (fn [l, x, y] => imps [mem i w, free_in_none i l] (all "u'" (imps [fm u', pr (To (Forall (i, u'), x))] (two_parts l u' y))) | _ => raise Empty)
      (fn _ => fn [l1, x, y] => (fn facts => fn hyps =>
        let
          val (outer, inner) = ([mem i w, free_in_none i l1], [fm u', pr (To (Forall (i, u'), x))])
          val facts = List.map D.assume (outer @ inner) @ facts
          val none = find_fact facts (free_in_none i l1)
          val {run, lam, given, ...} = logic facts
        in generalise [] outer (generalise ["u'"] inner (case hyps of
             [h] =>
               let
                 open Hilbert
                 val pu = To (p, u')
                 val not_in_p = mps (at [code p] none) [oc_here facts p l]
                 val move = (To (Forall (i, pu), To (p, Forall (i, u'))),
                   mps (use_rule Pr "quantified_implication" [] [i, code p, code u']) [find_fact facts (mem i w), form Fm facts p, form Fm facts u', not_in_p])
                 val (ha, hp) = (Assumed (1, Forall (i, pu)), Assumed (2, p))
                 val th = run (lam (1, Forall (i, pu)) (lam (2, p) (Ap (given (To (Forall (i, u'), x)), Ap (Ap (Step move, ha), hp)))))
                 val h = mps h [find_fact facts (mem i w), for_tail facts (p, l) (not_free i) none]
               in obtain (mps (at [code pu] h) [form Fm facts pu, #2 th]) (fn (a, both) =>
                    let val (h1, h2) = (D.conjE1 both, D.conjE2 both)
                    in give_two l1 u' y (Var a) [im_cons (learn h1 facts) (p, l, u', Var a) h1, h2] end) end
           | _ => give_two l1 u' y u' [im_nil facts u', find_fact facts (List.nth (inner, 1))])) end) | _ => raise Empty)))

    (* ---- if l is contained in m, and (l => x) is provable, then (m => x) is ---- *)
    val m = P "m"
    val more_assumptions = lemma (D.allI "m" (by_induction Im
      (fn [l, x, y] => Imp (contained l m, all "y'" (imps [im m x y', pr y] (pr y'))) | _ => raise Empty)
      (fn _ => fn [l1, x, y] => (fn facts => fn hyps => discharge (contained l1 m) (fn inside =>
        let
          val hs = [im m x y', pr y]
          val him = D.assume (hd hs)
          val facts = D.assume (pr y) :: learn him facts
        in generalise ["y'"] hs (case hyps of
             [h] => split_mp facts (m, p, x, y') him (fn (facts, a, b, h1, h2, h3) =>
               let
                 val h = mps h [for_tail facts (p, l) (fn u => oc u m) inside]
                 val tha = mps (at [code a] h) [h1, find_fact facts (pr y)]
                 val thb = assumption facts (m, p, b) h2 (mps (at [code p] inside) [oc_here facts p l])
                 val {mp, ...} = logic facts
               in #2 (mp (mp (To (a, To (b, y')), h3) (a, tha)) (b, thb)) end)
           | _ => mps (at [code m, code x, code y'] lift) [him, find_fact facts (pr y)]) end)) | _ => raise Empty)))

    (* ---- the theorem: if x is provable from l in Stage01, then (l => x) is provable in Stage00 ---- *)
    val every_proof_translates = lemma (by_induction Sq
      (fn [l, x] => all "y'" (Imp (im l x y', pr y')) | _ => raise Empty)
      (fn name => fn [l1, x] => (fn facts => fn hyps => D.allI "y'" (discharge (im l1 x y') (fn him =>
        let
          val premises = facts                  (* those of the clause, in its order *)
          val facts = learn him facts
          val {mp, identity, ...} = logic facts
        in case (name, hyps) of
             ("assumption", _) => assumption facts (l, p, y') him (find_fact facts (oc p l))
           | ("mp", [hp, hpq]) => split_mp facts (l, p, q, y') him (fn (facts, a, b, h1, h2, h3) =>
               let val {mp, ...} = logic facts
               in #2 (mp (mp (To (a, To (b, y')), h3) (a, mps (at [code a] hpq) [h1])) (b, mps (at [code b] hp) [h2])) end)
           | ("gen", [h]) =>
               let
                 val i = v "i1"
                 val th = mps (at [code l, code (Forall (i, p)), code y'] (at [i] under_quantifier))
                            [him, find_fact facts (mem i w), find_fact facts (free_in_none i l)]
               in obtain (mps (at [code p] th) [find_fact facts (fm p), #2 (identity (Forall (i, p)))]) (fn (a, both) =>
                    let
                      val (h1, h2) = (D.conjE1 both, D.conjE2 both)
                      val facts = learn h1 facts
                      val all_a = mps (use_rule Pr "gen" [] [i, a]) [find_fact facts (mem i w), find_fact facts (fm (Var a)), mps (at [a] h) [h1]]
                    in #2 (#mp (logic facts) (To (Forall (i, Var a), y'), h2) (Forall (i, Var a), all_a)) end) end
           | ("discharge", [h]) => mps (at [code y'] h) [im_cons facts (p, l, q, y') him]
           | ("more", [h]) =>
               let val m = P "m1"
               in obtain (mps (at [code p] (mps (at [code l] implication_exists) [form Ls facts l])) [form Fm facts p]) (fn (a, ha) =>
                    let val th = mps (at [code l, code p, a] (at [code m] more_assumptions)) [ha, find_fact facts (contained l m)]
                    in mps (at [code y'] th) [him, mps (at [a] h) [ha]] end) end
           | _ =>       (* an axiom: the same in Stage00 *)
               let val th = mps (use_rule Pr name [] (names (#vars (find_rule Pr name)))) (tl premises)
               in mps (at [code l, code x, code y'] lift) [him, th] end
        end))) | _ => raise Empty))

    val (lx, xx, yx) = (P "l", P "x", P "y")
    val stage01_to_stage00 = lemma (
      let val hs = [Meta ("Sq", [code lx, code xx]), im lx xx yx]
      in generalise ["l", "x", "y"] hs
           (mps (at [v "y"] (mps (at [v "l", v "x"] every_proof_translates) [D.assume (hd hs)])) [D.assume (List.nth (hs, 1))]) end)
    (* without assumptions the formula stays the same *)
    val nothing_new = lemma (
      let val h = Meta ("Sq", [code Nil, code xx])
          val fx = mps (at [code Nil, v "x"] provable_is_formula) [D.assume h]
      in generalise ["x"] [h] (mps (at [code Nil, v "x", v "x"] stage01_to_stage00) [D.assume h, im_nil [fx] xx]) end)
  end
end;
