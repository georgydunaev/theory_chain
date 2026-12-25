(* theory_chain/Stage00/workshop/definition_parameters/proof.ML: every proof with defined names gives a proof without
   them. Load after logic.ML. Untrusted: BASE checks each theorem. The proof on paper is in ../../DEFINITIONS.md. *)
structure Proof =
struct
  local
    open BaseLanguage BasePairs BaseInference Inductive Logic
    structure D = BaseTrees
    val (y', z', b') = (v "y'", v "z'", v "b'")
    val (i, j, l, m) = (v "i", v "j", v "l", v "m")
    fun new_fm a = Meta ("Fm'", [a])
    fun tr a b = Meta ("Tr", [a, b])
    fun pr a = Meta ("Pr", [a])
    fun is l m x y = Meta ("Is", [l, m, x, y])
    fun value l m i a = Meta ("Vl", [l, m, i, a])
    fun without i l = Meta ("No", [i, l])
    fun moved j i l m = Meta ("Sb", [j, i, l, m])
    fun new i = mem i w0
    val [h_variables, h_one, h_names, h_definitions, h_axioms] = List.map D.assume conditions
    fun in_w th = case D.concl th of In (i, _) => mps (at [i] h_variables) [th] | _ => raise BASE "in_w"
    (* each variable of the new system is one of the old *)
    fun widen facts = List.mapPartial (fn th => case D.concl th of
        In (_, c) => if c = w0 then SOME (in_w th) else NONE | _ => NONE) facts @ facts
    fun contradiction facts p goal = absurd goal (D.impE (find_fact facts (neg p)) (find_fact facts p))
    fun last_equation left = case List.rev left of (_, _, e) :: _ => e | [] => raise BASE "last_equation"
    fun assuming hs f = generalise [] hs (f (List.map D.assume hs))
    fun given x p f = D.allI x (discharge p f)
  in
    (* ==== instances of a template ==== *)
    (* ---- what is put for a variable ---- *)
    (* k name prems left: the clause that gives value l m i b', with the impossible ones refuted.
       clause: the one that gave value l m i a *)
    fun same_value clause us facts h goal k =
      cases Vl [] us facts h goal (fn name => fn prems => fn left =>
        let val known = prems @ facts
            val [_, _, Var i, _] = us
        in case (clause, name) of
             ("own", "own") => k prems left
           | ("own", _) => contradiction known (new i) goal
           | (_, "own") => contradiction known (new i) goal
           | ("here", "here") => k prems left
           | ("here", _) => absurd goal (D.impE (find_fact prems (differ i i)) (D.refl i))
           | ("later", "later") => k prems left
           | (_, _) =>                                       (* e: i is the first parameter *)
               let val e = case List.find (fn (s, _, _) => s = Var i) left of SOME (_, _, e) => e | NONE => raise BASE "same_value"
                   val (_, first) = sides e
               in absurd goal (D.impE (find_fact facts (differ first i)) (sym e)) end
        end)
    val value_unique = lemma (induct Vl []
      (fn [l, m, i, a] => all "b'" (Imp (value l m i b', eq b' a)) | _ => raise Empty) (fn name => fn facts => fn hyps =>
        let val us as [l, m, i, a] = #args (find_rule Vl name)
        in given "b'" (value (code l) (code m) (code i) b') (fn h =>
             same_value name [l, m, i, Var b'] facts h (eq b' (code a)) (fn prems => fn left =>
               if name = "later" then mps (at [b'] (hd hyps)) [find_fact prems (value (v "l1") (v "m1") (v "i1") b')]
               else last_equation left)) end))
    val value_is_another = lemma (D.allI "i'" (induct Vl []
      (fn [l, m, k, a] => imps [new (v "i'"), without (v "i'") m] (differ a (v "i'")) | _ => raise Empty) (fn name => fn facts => fn hyps =>
        let val [_, m, _, a] = #args (find_rule Vl name)
            val i = v "i'"
        in assuming [new i, without i (code m)] (fn hs as [hi, hm] =>
             if name = "own" then discharge (eq (code a) i) (fn e =>
               D.impE (rewrite "m!" (neg (new (v "m!"))) e (find_fact facts (neg (new (code a))))) hi)
             else cases No [i] [m] (hs @ facts) hm (differ (code a) i) (fn _ => fn prems => fn _ =>
               if name = "here" then find_fact prems (differ (code a) i)
               else mps (hd hyps) [hi, find_fact prems (without i (v "m1"))])) end)))
    val value_moves = lemma (D.allI "j" (D.allI "i'" (induct Vl []
      (fn [l, m, k, a] => alls ["n'", "b'"] (imps [new (v "i'"), moved j (v "i'") m (v "n'"), value l (v "n'") k b'] (becomes (j, v "i'") a b')) | _ => raise Empty)
      (fn name => fn facts => fn hyps =>
        let val [l, m, k, a] = #args (find_rule Vl name)
            val (i, n) = (v "i'", v "n'")
            val hs = [new i, moved j i (code m) n, value (code l) n (code k) b']
            val goal = becomes (j, i) (code a) b'
        in generalise ["n'", "b'"] hs (
             let val hs as [hi, hm, hv] = List.map D.assume hs
             in if name = "own" then
                  same_value name [l, Var n, k, Var b'] (hs @ facts) hv goal (fn _ => fn left =>
                    let val other = discharge (eq (code a) i) (fn e =>
                          D.impE (rewrite "m!" (neg (new (v "m!"))) e (find_fact facts (neg (new (code a))))) hi)
                    in ground [other, last_equation left] goal end)
                else cases Sb [j, i] [m, Var n] (hs @ facts) hm goal (fn _ => fn prems => fn left =>
                  let
                    val e = last_equation left                     (* n = Cons (b, m) *)
                    val (rest, n2) = case List.find (fn th => case D.concl th of Meta ("Sb", _) => true | _ => false) prems of
                        SOME th => (case D.concl th of Meta (_, ts) => (th, List.nth (ts, 3)) | _ => raise Empty) | NONE => raise Empty
                    val (_, c, _) = hd (List.rev left)
                    val c = case List.rev left of (_, c, _) :: _ => c | [] => raise Empty
                    val hv = rewrite "m!" (value (code l) (v "m!") (code k) b') e hv
                  in same_value name [l, c, k, Var b'] (prems @ hs @ facts) hv goal (fn prems2 => fn left2 =>
                       if name = "later" then mps (at [n2, b'] (hd hyps)) [hi, rest, find_fact prems2 (value (v "l1") n2 (v "i1") b')]
                       else
                         let val e = last_equation left2           (* b' = b *)
                             val (_, b) = sides e
                         in rewrite "m!" (becomes (j, i) (code a) (v "m!")) (sym e) (find_fact prems (becomes (j, i) (code a) b)) end) end)
             end) end))))

    (* ---- the same for a template ---- *)
    fun on_instances phi step = D.allI "l" (D.allI "m" (induct Is [l, m] (fn [x, y] => phi x y | _ => raise Empty)
      (fn name => fn facts => fn hyps => step name (#args (find_rule Is name)) facts hyps)))
    val (i1, j1, a1, b1, k1) = (v "i1", v "j1", v "a1", v "b1", v "k1")
    val [p, q, p2, q2] = List.map v ["p1", "q1", "p2", "q2"]
    fun known_all facts = List.map (find_fact facts)
    val fm = fn x => Meta ("Fm", [x])
    fun other_names k facts = (* k is not in w0, i is: k differs from i *)
      fn hi => case D.concl hi of
          In (i, _) => discharge (eq k i) (fn e => D.impE (rewrite "m!" (neg (new (v "m!"))) e (find_fact facts (neg (new k)))) hi)
        | _ => raise BASE "other_names"

    val instance_unique = lemma (on_instances (fn x => fn y => all "y'" (Imp (is l m x y', eq y' y)))
      (fn name => fn [x, y] => (fn facts => fn hyps => given "y'" (is l m (code x) y') (fn h =>
        cases Is [l, m] [x, Var y'] facts h (eq y' (code y)) (fn _ => fn prems => fn left =>
          let
            val e = last_equation left
            (* y' = c, and c is y up to the equations es *)
            fun finish es = D.subst "m!" (eq (v "m!") (code y)) (sym e)
              (with_equations es (eq (#2 (sides e)) (code y)) (fn Eq (a, _) => D.refl a | _ => raise BASE "instance_unique"))
            fun parts m0 = List.filter (fn th => case D.concl th of Meta (m1, _) => m1 = m0 | _ => false) prems
            fun last_of th = case D.concl th of Meta (_, ts) => List.last ts | _ => raise Empty
          in case name of
               "falsum" => e
             | "member" => finish (ListPair.map (fn (th, (i, a)) => mps (at [last_of th] (mps (at [l, m, i, a] value_unique) [find_fact facts (value l m i a)])) [th])
                 (parts "Vl", [(i1, a1), (j1, b1)]))
             | _ => finish (ListPair.map (fn (th, h) => mps (at [last_of th] h) [th]) (parts "Is", hyps)) end))) | _ => raise Empty))

    val instance_not_free = lemma (D.allI "i" (on_instances (fn _ => fn y => imps [new i, without i m] (Meta ("Nf", [i, y])))
      (fn name => fn _ => fn facts => fn hyps => assuming [new i, without i m] (fn hs as [hi, _] =>
        let
          val hyps = List.map (fn h => mps h hs) hyps
          fun by vars ths = mps (use_rule Nf name [i] vars) (in_w hi :: ths)
          fun another k a = mps (mps (at [i, l, m, k, a] value_is_another) [find_fact facts (value l m k a)]) hs
        in case name of
             "falsum" => by [] []
           | "member" => by [a1, b1] (known_all facts [mem a1 w, mem b1 w] @ [another i1 a1, another j1 b1])
           | "to" => by [p2, q2] (known_all facts [fm p2, fm q2] @ hyps)
           | _ => by [k1, p2] (known_all facts [mem k1 w, fm p2] @ hyps) end))))

    val instance_free_for = lemma (D.allI "j" (D.allI "i" (on_instances (fn _ => fn y => imps [new j, new i] (Meta ("Ff", [j, i, y])))
      (fn name => fn _ => fn facts => fn hyps => assuming [new j, new i] (fn hs as [hj, hi] =>
        let
          val hyps = List.map (fn h => mps h hs) hyps
          fun by vars ths = mps (use_rule Ff name [j, i] vars) (in_w hj :: in_w hi :: ths)
        in case name of
             "falsum" => by [] []
           | "member" => by [a1, b1] (known_all facts [mem a1 w, mem b1 w])
           | "to" => by [p2, q2] (known_all facts [fm p2, fm q2] @ hyps)
           | _ => by [k1, p2] (find_fact facts (mem k1 w) :: other_names k1 facts hj :: find_fact facts (fm p2) :: hyps) end)))))

    val instance_moves = lemma (D.allI "j" (D.allI "i" (on_instances
      (fn x => fn y => alls ["n'", "z'"] (imps [new j, new i, moved j i m (v "n'"), is l (v "n'") x z'] (Meta ("Su", [j, i, y, z']))))
      (fn name => fn [x, y] => (fn facts => fn hyps =>
        let val n = v "n'"
            val hs = [new j, new i, moved j i m n, is l n (code x) z']
        in generalise ["n'", "z'"] hs (
          let val hs as [hj, hi, hm, hz] = List.map D.assume hs
          in cases Is [l, n] [x, Var z'] facts hz (Meta ("Su", [j, i, code y, z'])) (fn _ => fn prems => fn left =>
               let
                 val e = last_equation left                        (* z' = the instance c *)
                 val c = case List.rev left of (_, c, _) :: _ => c | [] => raise Empty
                 fun by vars ths = mps (use_rule Su name [j, i] vars) (in_w hj :: in_w hi :: ths)
                 fun parts m0 = List.filter (fn th => case D.concl th of Meta (m1, _) => m1 = m0 | _ => false) prems
                 fun last_of th = case D.concl th of Meta (_, ts) => List.last ts | _ => raise Empty
                 val rest = ListPair.map (fn (th, h) => mps (at [n, last_of th] h) [hj, hi, hm, th]) (parts "Is", hyps)
                 val new_parts = List.map last_of (parts "Is")
                 val new_formulas = List.map (fn x => find_fact prems (fm x)) new_parts
                 val th = case name of
                     "falsum" => by [] []
                   | "member" =>
                       let
                         val values = parts "Vl"
                         val [a2, b2] = List.map last_of values
                         val moves = ListPair.map (fn (th, (k, a)) =>
                           mps (at [n, last_of th] (mps (at [j, i, l, m, k, a] value_moves) [find_fact facts (value l m k a)])) [hi, hm, th])
                           (values, [(i1, a1), (j1, b1)])
                       in by [a1, b1, a2, b2] (known_all facts [mem a1 w, mem b1 w] @ known_all prems [mem a2 w, mem b2 w] @ moves) end
                   | "to" => by ([p2, q2] @ new_parts) (known_all facts [fm p2, fm q2] @ new_formulas @ rest)
                   | _ => by ([k1, p2] @ new_parts) (find_fact facts (mem k1 w) :: other_names k1 facts hi :: find_fact facts (fm p2) :: new_formulas @ rest)
               in rewrite "m!" (Meta ("Su", [j, i, code y, v "m!"])) (sym e) th end) end) end) | _ => raise Empty))))

    (* h: y is the translation of the name d with the variables us. k gets the template and its instance *)
    fun template facts (d, us) y h goal k =
      cases Tr [] [Named (d, Var us), Var y] facts h goal (fn _ => fn prems => fn _ =>
        let val instance = case List.find (fn th => case D.concl th of Meta ("Is", _) => true | _ => false) prems of SOME th => th | NONE => raise Empty
        in case D.concl instance of
             Meta (_, [parameters, _, x, _]) =>
               k (parameters, x, find_fact prems (mem (code (To (Named (d, Var parameters), Var x))) (v "e0")), instance)
           | _ => raise Empty end)
    (* two instances of templates of the same name: the second one, for the template of the first *)
    fun same_template d (params, x, in_e, _) (params2, x2, in_e2, instance2) us2 y2 =
      let val both = mps (at [d, params2, x2, params, x] h_one) [in_e2, in_e]
      in rewrite "m!" (is params us2 (v "m!") y2) (D.conjE2 both) (rewrite "m!" (is (v "m!") us2 x2 y2) (D.conjE1 both) instance2) end

    (* ==== the translation ==== *)
    fun arguments (r : relation) name = #args (find_rule r name)
    (* pairs: names of formulas and their translations. The translation of the code u *)
    fun star pairs u =
      let val go = star pairs in
        case u of
          Var a => (case List.find (fn (b, _) => a = b) pairs of SOME (_, c) => c | NONE => raise BASE "star")
        | To (p, q) => To (go p, go q) | Forall (i, p) => Forall (i, go p) | _ => u end
    val new_form = form Fn
    fun translate pairs facts u =
      let
        val goal = tr (code u) (code (star pairs u))
        val known = find_fact facts
        fun by name first ps =
          mps (use_rule Tr name [] (first @ List.map code ps @ List.map (code o star pairs) ps))
            (List.map (known o new) first @ List.map (new_form facts) ps @ List.map (form Fm facts o star pairs) ps @ List.map (translate pairs facts) ps)
      in
        if has facts goal then known goal else
        case u of
          Falsum => use_rule Tr "falsum" [] []
        | Member (i, j) => mps (use_rule Tr "member" [] [i, j]) [known (new i), known (new j)]
        | To (p, q) => by "to" [] [p, q] | Forall (i, p) => by "forall" [i] [p]
        | _ => raise BASE "translate"
      end
    fun names_of u = case u of Var a => [a] | To (p, q) => names_of p @ names_of q | Forall (_, p) => names_of p | _ => []
    val (d1, l1) = (v "d1", v "l1")

    (* ---- each formula has exactly one translation ---- *)
    val translation_is_formula = lemma (
      induct Tr [] (fn [a, b] => conj (new_fm a) (fm b) | _ => raise Empty) (fn name => fn facts => fn _ =>
        case arguments Tr name of [u, u2] => D.conjI (new_form facts u) (form Fm (widen facts) u2) | _ => raise Empty))
    fun learn th facts = case D.concl th of
        Meta ("Tr", ts) => let val both = mps (at ts translation_is_formula) [th] in th :: D.conjE1 both :: D.conjE2 both :: facts end
      | _ => th :: facts

    val translation_exists = lemma (
      induct Fn [] (fn [a] => ex "y'" (tr a y') | _ => raise Empty) (fn name => fn facts => fn hyps =>
        let
          val u = hd (arguments Fn name)
          fun go (a :: rest) (h :: hyps) facts pairs = obtain h (fn (b, tb) => go rest hyps (learn tb facts) ((a, Var b) :: pairs))
            | go _ _ facts pairs = D.exI "y'" (tr (code u) y') (code (star pairs u)) (translate pairs facts u)
        in if name = "named" then mps (at [d1, l1] h_names) [new_form facts u] else go (names_of u) hyps (widen facts) [] end))

    val translation_unique = lemma (
      induct Tr [] (fn [a, b] => all "y'" (Imp (tr a y', eq b y')) | _ => raise Empty) (fn name => fn facts => fn hyps =>
        let
          val (u, u2) = case arguments Tr name of [u, u2] => (u, u2) | _ => raise Empty
          val goal = eq (code u2) y'
        in given "y'" (tr (code u) y') (fn h =>
          if name = "named" then
            let val (k, instance) = (k1, find_fact facts (is k1 l1 p p2))
                val here = (k, p, find_fact facts (mem (code (To (Named (d1, Var k), Var p))) (v "e0")), instance)
            in template facts (d1, l1) y' h goal (fn there =>
                 sym (mps (at [y'] (mps (at [k, l1, p, p2] instance_unique) [instance])) [same_template d1 here there l1 y'])) end
          else
          cases Tr [] [u, Var y'] facts h goal (fn _ => fn prems => fn left =>
            let
              (* for each part a of u: its translation in u2 is equal to the one found in the case *)
              fun other a = case List.find (fn th => case D.concl th of Meta ("Tr", [b, _]) => a = b | _ => false) prems of
                  SOME th => (case D.concl th of Meta (_, [_, c]) => (c, th) | _ => raise BASE "unique") | NONE => raise BASE "unique"
              val eqs = ListPair.map (fn (a, h) => let val (c, th) = other a in mps (at [c] h) [th] end) (names_of u, hyps)
              val result = star (List.map (fn a => (a, Var (#1 (other a)))) (names_of u)) u
              val same = with_equations eqs (eq (code u2) (code result)) (fn Eq (a, _) => D.refl a | _ => raise BASE "unique")
            in D.subst "m!" (eq (code u2) (v "m!")) (sym (last_equation left)) same end)) end))       (* y' = result *)

    (* ---- a formula of both systems is its own translation ---- *)
    val old_is_unchanged = lemma (
      induct Fb [] (fn [a] => conj (new_fm a) (tr a a) | _ => raise Empty) (fn name => fn facts => fn hyps =>
        let val u = hd (arguments Fb name)
            val facts = List.foldl (fn (h, facts) => learn (D.conjE2 h) facts) (widen facts) hyps
        in D.conjI (new_form facts u) (translate (List.map (fn a => (a, Var a)) (names_of u)) facts u) end))

    (* ---- the tools of the inductions below ---- *)
    (* k gets the translations of the formulas among the variables of the clause *)
    fun with_translations facts vars k =
      let
        fun go [] facts pairs = k facts pairs
          | go (a :: rest) facts pairs =
              if has facts (new_fm a) then
                obtain (mps (at [a] translation_exists) [find_fact facts (new_fm a)]) (fn (b, tb) => go rest (learn tb facts) ((a, Var b) :: pairs))
              else go rest facts pairs
      in go (names vars) (widen facts) [] end
    (* for every translation y' of u: goal y'. th proves it for the translation that star gives *)
    fun for_translation y (pairs, facts, u) goal th =
      let val x = case y of Free x => x | _ => raise BASE "for_translation"
      in given x (tr (code u) y) (fn him =>
        let val e = mps (at [y] (mps (at [code u, code (star pairs u)] translation_unique) [translate pairs facts u])) [him]
        in rewrite "m!" (goal (v "m!")) e th end) end
    (* the clause of the old relation r, for the translations; facts: its premises for them *)
    fun by_old (r : relation) name ps pairs facts =
      let
        val c = find_rule r name
        val {prems, ...} = put_rule (List.mapPartial (fn (Free x, u) => SOME (x, code u) | _ => NONE) pairs) c
        fun value x = case List.find (fn (a, _) => a = v x) pairs of SOME (_, u) => code u | NONE => v x
      in mps (use_rule r name ps (List.map value (#vars c)))
           (List.map (fn Rec us => find_fact facts (holds r ps (List.map code us)) | Cond f => find_fact facts f) prems) end
    (* hyps: for each premise Rec of the clause, "for every translation" of its formulas; here for those of star *)
    fun parts (r : relation) name pairs facts hyps =
      let val recs = List.mapPartial (fn Rec us => SOME us | Cond _ => NONE) (#prems (find_rule r name))
      in ListPair.map (fn (us, h) =>
        List.foldl (fn (u, h) => mps (at [code (star pairs u)] h) [translate pairs facts u]) h us) (recs, hyps) end
    val variables_of = fn r : relation => fn name => #vars (find_rule r name)

    (* ---- if i is not free in x, then not in its translation ---- *)
    val not_free_translates = lemma (D.allI "i" (induct Nn [i]
      (fn [a] => all "y'" (Imp (tr a y', Meta ("Nf", [i, y']))) | _ => raise Empty) (fn name => fn facts => fn hyps =>
        let val u = hd (arguments Nn name)
        in if name = "named" then given "y'" (tr (code u) y') (fn h =>
             template facts (d1, l1) y' h (Meta ("Nf", [i, y'])) (fn (k, x, _, instance) =>
               mps (mps (at [i, k, l1, x, y'] instance_not_free) [instance]) (known_all facts [new i, without i l1])))
           else with_translations facts (variables_of Nn name) (fn facts => fn pairs =>
             for_translation y' (pairs, facts, u) (fn b => Meta ("Nf", [i, b]))
               (by_old Nf name [i] pairs (parts Nn name pairs facts hyps @ facts))) end)))
    (* th: i is not free in u *)
    fun not_free_too pairs facts i u th =
      mps (at [code (star pairs u)] (mps (at [i, code u] not_free_translates) [th])) [translate pairs facts u]

    (* ---- if j is free for i in x, then in its translation ---- *)
    val free_for_translates = lemma (D.allI "j" (D.allI "i" (induct Fr [j, i]
      (fn [a] => all "y'" (Imp (tr a y', Meta ("Ff", [j, i, y']))) | _ => raise Empty) (fn name => fn facts => fn hyps =>
        let val u = hd (arguments Fr name)
        in if name = "named" then given "y'" (tr (code u) y') (fn h =>
             template facts (d1, l1) y' h (Meta ("Ff", [j, i, y'])) (fn (k, x, _, instance) =>
               mps (mps (at [j, i, k, l1, x, y'] instance_free_for) [instance]) (known_all facts [new j, new i])))
           else with_translations facts (variables_of Fr name) (fn facts => fn pairs =>
             for_translation y' (pairs, facts, u) (fn b => Meta ("Ff", [j, i, b]))
               (by_old Ff name [j, i] pairs
                 ((if name = "absent" then [not_free_too pairs facts i u (find_fact facts (Meta ("Nf'", [i, code u])))]
                   else parts Fr name pairs facts hyps) @ facts))) end))))

    (* ---- if y is x[j/i], then the same holds for their translations ---- *)
    val substitution_translates = lemma (D.allI "j" (D.allI "i" (induct Sn [j, i]
      (fn [a, b] => all "y'" (Imp (tr a y', all "z'" (Imp (tr b z', Meta ("Su", [j, i, y', z']))))) | _ => raise Empty) (fn name => fn facts => fn hyps =>
        let val (u, u2) = case arguments Sn name of [u, u2] => (u, u2) | _ => raise Empty
            val (m1, goal) = (v "m1", Meta ("Su", [j, i, y', z']))
        in if name = "named" then given "y'" (tr (code u) y') (fn h => given "z'" (tr (code u2) z') (fn h2 =>
             template facts (d1, l1) y' h goal (fn one => template facts (d1, m1) z' h2 goal (fn two =>
               let val (k, x, _, instance) = one
               in mps (at [m1, z'] (mps (at [j, i, k, l1, x, y'] instance_moves) [instance]))
                    (known_all facts [new j, new i, moved j i l1 m1] @ [same_template d1 one two m1 z']) end))))
           else with_translations facts (variables_of Sn name) (fn facts => fn pairs =>
             for_translation y' (pairs, facts, u) (fn a => all "z'" (Imp (tr (code u2) z', Meta ("Su", [j, i, a, z']))))
               (for_translation z' (pairs, facts, u2) (fn b => Meta ("Su", [j, i, code (star pairs u), b]))
                 (by_old Su name [j, i] pairs (parts Sn name pairs facts hyps @ facts)))) end))))

    (* ---- the theorem: if x is provable in the new system, then its translation is provable in the old one ---- *)
    val every_proof_translates = lemma (induct Pn []
      (fn [a] => all "y'" (Imp (tr a y', pr y')) | _ => raise Empty) (fn name => fn facts => fn hyps =>
        let val u = hd (arguments Pn name)
        in with_translations facts (variables_of Pn name) (fn facts => fn pairs =>
             let
               val tr_of = fn a => translate pairs facts (Var a)
               fun st a = code (star pairs (Var a))
               (* the conditions of the axioms, for the translations *)
               fun carried th = case D.concl th of
                   Meta ("Nf'", [i, a]) => [not_free_too pairs facts i (Var a) th]
                 | Meta ("Ff'", [j, i, a]) => [mps (at [st a] (mps (at [j, i, a] free_for_translates) [th])) [tr_of a]]
                 | Meta ("Su'", [j, i, a, b]) => [mps (at [st b] (mps (at [st a] (mps (at [j, i, a, b] substitution_translates) [th])) [tr_of a])) [tr_of b]]
                 | In (a, Free "s") => [mps (at [a, st a] h_axioms) [th, tr_of a]]
                 | _ => []
               fun defined () = mps (at [p, q, st p, st q] h_definitions) [find_fact facts (mem (code (To (Var p, Var q))) (v "c0")), tr_of p, tr_of q]
             in for_translation y' (pairs, facts, u) pr
                  (case name of
                     "unfold" => D.conjE1 (defined ()) | "fold" => D.conjE2 (defined ())
                   | _ => by_old Pr name [] pairs (parts Pn name pairs facts hyps @ List.concat (List.map carried facts) @ facts)) end) end))
    val (x, y) = (v "x", v "y")
    val translated_theorem = lemma (generalise ["x", "y"] [Meta ("Pr'", [x]), tr x y]
      (mps (at [y] (mps (at [x] every_proof_translates) [D.assume (Meta ("Pr'", [x]))])) [D.assume (tr x y)]))
    (* so the names prove nothing new about the formulas of both systems *)
    val nothing_new = lemma (generalise ["x"] [Meta ("Pr'", [x]), Meta ("Fb", [x])]
      (mps (at [x, x] translated_theorem) [D.assume (Meta ("Pr'", [x])), D.conjE2 (mps (at [x] old_is_unchanged) [D.assume (Meta ("Fb", [x]))])]))
  end
end;
