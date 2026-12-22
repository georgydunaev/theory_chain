(* theory_chain/Stage00/workshop/translation.ML: the translation carries proofs with "=" to proofs without it.
   Load after logic.ML. Untrusted: BASE checks each theorem. *)
structure Translation =
struct
  local
    open BaseLanguage BasePairs BaseInference Inductive Logic
    structure D = BaseTrees
    val (x, y) = (v "x", v "y")
    fun h_all p = D.assume p
  in
    (* the hypotheses about the variables *)
    val w_in_w2 = all "x" (Imp (mem x w, mem x w2))
    val z_in_w2 = mem z w2
    val z_new = neg (mem z w)
    val axioms_translated =     (* the translation of each axiom in t is an axiom in u *)
      all "x" (all "y" (Imp (Meta ("Tr", [x, y]), Imp (mem x (v "t"), mem y (v "u")))))

    fun find_fact facts p =
      case List.find (fn th => D.concl th = p) facts of SOME th => th | NONE => raise BASE "find_fact"
    fun has facts p = List.exists (fn th => D.concl th = p) facts
    fun in_w2 facts i =
      if has facts (mem i w2) then find_fact facts (mem i w2)
      else if i = z then D.assume z_in_w2
      else D.impE (D.allE i (D.assume w_in_w2)) (find_fact facts (mem i w))
    fun in_class facts c i = if c = w then find_fact facts (mem i w) else in_w2 facts i
    (* a and b are different variables: known, or one is z and the other is in w *)
    fun different facts a b =
      let val p = differ a b in
        if has facts p then find_fact facts p
        else if has facts (differ b a) then ground [find_fact facts (differ b a)] p
        else if a = z then ground [D.assume z_new, find_fact facts (mem b w)] p
        else if b = z then ground [D.assume z_new, find_fact facts (mem a w)] p
        else raise BASE "different"
      end

    (* ---- builders: a relation for a compound code, from facts about its names ---- *)
    fun form (r : relation, c) facts u =
      if has facts (holds r [] [code u]) then find_fact facts (holds r [] [code u]) else
      case u of
        Var _ => raise BASE ("form: nothing known, " ^ #meta r)
      | Falsum => use_rule r "falsum" [] []
      | Same (i, j) => mps (use_rule r "same" [] [i, j]) [in_class facts c i, in_class facts c j]
      | Member (i, j) => mps (use_rule r "member" [] [i, j]) [in_class facts c i, in_class facts c j]
      | To (p, q) => mps (use_rule r "to" [] [code p, code q]) [form (r, c) facts p, form (r, c) facts q]
      | Forall (i, p) => mps (use_rule r "forall" [] [i, code p]) [in_class facts c i, form (r, c) facts p]
    val fform = form (Fm, w)
    val gform = form (Gm, w2)
    fun not_free facts i u =     (* in the language without "=" *)
      if has facts (Meta ("Ng", [i, code u])) then find_fact facts (Meta ("Ng", [i, code u])) else
      case u of
        Falsum => mps (use_rule Ng "falsum" [i] []) [in_w2 facts i]
      | Member (a, b) => mps (use_rule Ng "member" [i] [a, b]) [in_w2 facts i, in_w2 facts a, in_w2 facts b, different facts a i, different facts b i]
      | To (p, q) => mps (use_rule Ng "to" [i] [code p, code q]) [in_w2 facts i, gform facts p, gform facts q, not_free facts i p, not_free facts i q]
      | Forall (k, p) =>
          if k = i then mps (use_rule Ng "bound" [i] [code p]) [in_w2 facts i, gform facts p]
          else mps (use_rule Ng "forall" [i] [k, code p]) [in_w2 facts i, in_w2 facts k, gform facts p, not_free facts i p]
      | _ => raise BASE "not_free"
    fun value facts (j, i) a a2 =
      let val p = becomes (j, i) a a2 in
        if has facts p then find_fact facts p
        else if a = i andalso a2 = j then ground [] p
        else if a = a2 then ground [different facts a i] p
        else raise BASE "value"
      end
    fun substitute facts (j, i) u u2 =
      let val goal = Meta ("Sg", [j, i, code u, code u2]) in
      if has facts goal then find_fact facts goal else
      case (u, u2) of
        (Falsum, Falsum) => mps (use_rule Sg "falsum" [j, i] []) [in_w2 facts j, in_w2 facts i]
      | (Member (a, b), Member (a2, b2)) =>
          mps (use_rule Sg "member" [j, i] [a, b, a2, b2]) [in_w2 facts j, in_w2 facts i, in_w2 facts a, in_w2 facts b, in_w2 facts a2, in_w2 facts b2, value facts (j, i) a a2, value facts (j, i) b b2]
      | (To (p, q), To (p2, q2)) =>
          mps (use_rule Sg "to" [j, i] [code p, code q, code p2, code q2])
            [in_w2 facts j, in_w2 facts i, gform facts p, gform facts q, gform facts p2, gform facts q2, substitute facts (j, i) p p2, substitute facts (j, i) q q2]
      | (Forall (k, p), Forall (_, p2)) =>
          mps (use_rule Sg "forall" [j, i] [k, code p, code p2])
            [in_w2 facts j, in_w2 facts i, in_w2 facts k, different facts k i, different facts k j, gform facts p, gform facts p2, substitute facts (j, i) p p2]
      | _ => raise BASE "substitute" end
    fun translate facts u u2 =
      let val goal = Meta ("Tr", [code u, code u2]) in
      if has facts goal then find_fact facts goal else
      case (u, u2) of
        (Falsum, Falsum) => use_rule Tr "falsum" [] []
      | (Same (a, b), _) => mps (use_rule Tr "same" [] [a, b]) [find_fact facts (mem a w), find_fact facts (mem b w)]
      | (Member (a, b), _) => mps (use_rule Tr "member" [] [a, b]) [find_fact facts (mem a w), find_fact facts (mem b w)]
      | (To (p, q), To (p2, q2)) =>
          mps (use_rule Tr "to" [] [code p, code q, code p2, code q2])
            [fform facts p, fform facts q, gform facts p2, gform facts q2, translate facts p p2, translate facts q q2]
      | (Forall (k, p), Forall (_, p2)) =>
          mps (use_rule Tr "forall" [] [k, code p, code p2]) [find_fact facts (mem k w), fform facts p, gform facts p2, translate facts p p2]
      | _ => raise BASE "translate" end

    (* name x := t in the goal, for an equation x = t left over by cases *)
    fun with_left left goal prove = with_equations (List.map (fn (_, _, e) => e) left) goal prove
    fun code_at (_, r, _) = r
    fun discharge p f = D.impI p (f (D.assume p))
    fun tr a b = Meta ("Tr", [a, b])

    (* ---- the translation of a formula is a formula without "=" ---- *)
    val translation_is_formula = lemma (
      induct Tr [] (fn [a, b] => conj (Meta ("Fm", [a])) (Meta ("Gm", [b])) | _ => raise Empty) (fn name => fn facts => fn _ =>
        let val [u, u2] = #args (find_rule Tr name) in D.conjI (fform facts u) (gform facts u2) end))

    fun range facts th = case D.concl th of
        Meta ("Tr", [a, b]) => th :: D.conjE1 (mps (at [a, b] translation_is_formula) [th]) ::
                               D.conjE2 (mps (at [a, b] translation_is_formula) [th]) :: facts
      | _ => th :: facts
    fun learn facts ths = List.foldl (fn (th, fs) => range fs th) facts ths

    (* ---- every formula has a translation ---- *)
    val translation_exists = lemma (
      let
        fun has_tr a = ex "y'" (tr a (v "y'"))
        fun give u u2 facts = D.exI "y'" (tr (code u) (v "y'")) (code u2) (translate facts u u2)
      in induct Fm [] (fn [a] => has_tr a | _ => raise Empty) (fn name => fn facts => fn hyps =>
        case (name, hyps) of
          ("falsum", _) => give Falsum Falsum facts
        | ("same", _) => give (Same (v "i1", v "j1")) (same_elements (z, v "i1", v "j1")) facts
        | ("member", _) => give (Member (v "i1", v "j1")) (Member (v "i1", v "j1")) facts
        | ("to", [h1, h2]) => obtain h1 (fn (a, ta) => obtain h2 (fn (b, tb) =>
            give (To (P "p1", P "r1")) (To (Var a, Var b)) (learn facts [ta, tb])))
        | ("forall", [h]) => obtain h (fn (a, ta) => give (Forall (v "k1", P "p1")) (Forall (v "k1", Var a)) (learn facts [ta]))
        | _ => raise BASE "translation_exists") end)

    (* ---- a formula has only one translation ---- *)
    fun congruent u u2 eqs =     (* code u = code u2, where each name of u has an equation name = name *)
      with_equations eqs (eq (code u) (code u2)) (fn goal => case goal of Eq (a, _) => D.refl a | _ => raise BASE "congruent")
    val translation_unique = lemma (
      induct Tr [] (fn [a, b] => all "y'" (Imp (tr a (v "y'"), eq b (v "y'"))) | _ => raise Empty) (fn name => fn facts => fn hyps =>
        let
          val [u, u2] = #args (find_rule Tr name)
          val y2 = v "y'"
          val goal = eq (code u2) y2
        in D.allI "y'" (discharge (tr (code u) y2) (fn h =>
          cases Tr [] [u, Var y2] facts h goal (fn _ => fn prems => fn left =>
            with_left left goal (fn goal =>
              case (name, hyps) of
                ("to", [h1, h2]) =>
                  let val [(_, To (Var a, Var b), _)] = left
                      val (e1, e2) = (mps (at [a] h1) [find_fact prems (tr (v "p1") a)], mps (at [b] h2) [find_fact prems (tr (v "r1") b)])
                  in congruent u2 (To (Var a, Var b)) [e1, e2] end
              | ("forall", [h1]) =>
                  let val [(_, Forall (k, Var a), _)] = left
                      val e1 = mps (at [a] h1) [find_fact prems (tr (v "p1") a)]
                  in congruent u2 (Forall (k, Var a)) [e1] end
              | _ => (case goal of Eq (s, _) => D.refl s | _ => raise BASE "translation_unique"))))) end))

    fun unique t1 t2 = case (D.concl t1, D.concl t2) of
        (Meta (_, [a, b]), Meta (_, [_, c])) => mps (at [c] (mps (at [a, b] translation_unique) [t1])) [t2]
      | _ => raise BASE "unique"

    (* ---- not free: a variable of w that is not free in p is not free in the translation ---- *)
    val i_in_w = mem (v "i") w
    val translation_not_free = lemma (
      let
        val th = induct Nf [v "i"] (fn [a] => all "y'" (Imp (tr a (v "y'"), Meta ("Ng", [v "i", v "y'"]))) | _ => raise Empty)
          (fn name => fn facts => fn hyps =>
            let
              val [u] = #args (find_rule Nf name)
              val y2 = v "y'"
              val goal = Meta ("Ng", [v "i", y2])
              val facts = D.assume i_in_w :: facts
            in D.allI "y'" (discharge (tr (code u) y2) (fn h =>
              cases Tr [] [u, Var y2] facts h goal (fn _ => fn prems => fn left =>
                with_left left goal (fn _ =>
                  let
                    val facts = learn (prems @ facts) (List.filter (fn th => case D.concl th of Meta ("Tr", _) => true | _ => false) prems)
                    val more = List.concat (List.map (fn h => case D.concl h of
                        All _ => List.mapPartial (fn th => case (D.concl th, instantiate (v "q!") (case D.concl h of All b => b | p => p)) of
                          (Meta ("Tr", [a, b]), Imp (Meta (_, [a', _]), _)) => if a = a' then SOME (mps (at [b] h) [th]) else NONE
                        | _ => NONE) prems | _ => []) hyps)
                    val [(_, r, _)] = left
                  in not_free (more @ facts) (v "i") r end)))) end)
      in D.allI "i" (D.impI i_in_w th) end)

    (* ---- substitution: if j is free for i in p, and q is p[j/i], then the translations of p and q
       are related in the same way. So the translation never causes a capture ---- *)
    val j_in_w = mem (v "j") w
    val translation_substitution = lemma (
      let
        val (i, j) = (v "i", v "j")
        fun sg a b = Meta ("Sg", [j, i, a, b])
        fun phi [a, b] = all "x'" (Imp (tr a (v "x'"), ex "y'" (conj (tr b (v "y'")) (sg (v "x'") (v "y'")))))
          | phi _ = raise Empty
        val th = induct Sf [j, i] phi (fn name => fn facts => fn hyps =>
          let
            val [u, u2] = #args (find_rule Sf name)
            val x2 = v "x'"
            val goal = ex "y'" (conj (tr (code u2) (v "y'")) (sg x2 (v "y'")))
            val facts = D.assume i_in_w :: D.assume j_in_w :: facts
          in D.allI "x'" (discharge (tr (code u) x2) (fn h =>
            cases Tr [] [u, Var x2] facts h goal (fn _ => fn prems => fn left =>
              with_left left goal (fn _ =>
                let
                  val [(_, r, _)] = left
                  val facts = learn (prems @ facts) (List.filter (fn th => case D.concl th of Meta ("Tr", _) => true | _ => false) prems)
                  fun give r2 facts th =
                    D.exI "y'" (conj (tr (code u2) (v "y'")) (sg (code r) (v "y'"))) (code r2) (D.conjI (translate facts u2 r2) (th facts))
                  fun sub r2 facts = substitute facts (j, i) r r2
                  fun by_hyp h a k = obtain (mps (at [a] h) [case D.concl h of
                        All b => (case instantiate a b of Imp (p, _) => find_fact prems p | _ => raise BASE "by_hyp") | _ => raise BASE "by_hyp"])
                      (fn (b, both) => k (b, [D.conjE1 both, D.conjE2 both]))
                in
                  case (name, r, hyps) of
                    ("falsum", _, _) => give Falsum facts (sub Falsum)
                  | ("same", _, _) => let val r2 = same_elements (z, v "a2", v "b2") in give r2 facts (sub r2) end
                  | ("member", _, _) => give (Member (v "a2", v "b2")) facts (sub (Member (v "a2", v "b2")))
                  | ("to", To (Var a, Var b), [h1, h2]) =>
                      by_hyp h1 a (fn (a2, new1) => by_hyp h2 b (fn (b2, new2) =>
                        let val r2 = To (Var a2, Var b2) in give r2 (learn facts (new1 @ new2)) (sub r2) end))
                  | ("none", Forall (k, Var a), _) =>
                      give r facts (fn facts =>
                        let val nf = mps (at [code r] (mps (at [code u] (mps (at [i] translation_not_free) [find_fact facts i_in_w]))
                                                      [find_fact facts (Meta ("Nf", [i, code u]))])) [translate facts u r]
                        in mps (use_rule Sg "none" [j, i] [k, a]) [in_w2 facts j, in_w2 facts i, in_w2 facts k, gform facts (Var a), nf] end)
                  | ("forall", Forall (k, Var a), [h1]) =>
                      by_hyp h1 a (fn (a2, new) => let val r2 = Forall (k, Var a2) in give r2 (learn facts new) (sub r2) end)
                  | _ => raise BASE "translation_substitution"
                end)))) end)
      in D.allI "j" (D.allI "i" (D.impI j_in_w (D.impI i_in_w th))) end)

  end
end;
