(* theory_chain/Stage00/workshop/definition/proof.ML: every proof with a defined name gives a proof without it. Load
   after logic.ML. Untrusted: BASE checks each theorem. The proof on paper is in ../../DEFINITIONS.md. *)
structure Proof =
struct
  local
    open BaseLanguage BasePairs BaseInference Inductive Logic
    structure D = BaseTrees
    structure Deduction = Proof
    val (x, y, z', y') = (v "x", v "y", v "z'", v "y'")
    val (i, j) = (v "i", v "j")
    val new_form = form Fn
    fun new_fm a = Meta ("Fm'", [a])
    fun tr a b = Meta ("Tr", [a, b])
    fun pr a = Meta ("Pr", [a])
    val (hd_formula, hd_closed, h_axioms) = (D.assume d_is_formula, D.assume d_is_closed, D.assume axioms_translate)
    fun arguments (r : relation) name = #args (find_rule r name)
    (* pairs: names of formulas and their translations. The translation of the code u *)
    fun star pairs u =
      let val go = star pairs in
        case u of
          Var a => (case List.find (fn (b, _) => a = b) pairs of SOME (_, c) => c | NONE => raise BASE "star")
        | To (p, q) => To (go p, go q) | Forall (i, p) => Forall (i, go p) | Defined => Logic.d | _ => u end
    fun translate pairs facts u =
      let
        val goal = tr (code u) (code (star pairs u))
        val known = find_fact facts
        fun by name first ps =
          mps (use_rule Tr name [] (first @ List.map code ps @ List.map (code o star pairs) ps))
            (List.map (fn i => known (mem i w)) first @ List.map (new_form facts) ps @ List.map (form Fm facts o star pairs) ps @ List.map (translate pairs facts) ps)
      in
        if has facts goal then known goal else
        case u of
          Falsum => use_rule Tr "falsum" [] []
        | Member (i, j) => mps (use_rule Tr "member" [] [i, j]) [known (mem i w), known (mem j w)]
        | To (p, q) => by "to" [] [p, q] | Forall (i, p) => by "forall" [i] [p]
        | Defined => mps (use_rule Tr "defined" [] []) [hd_formula]
        | _ => raise BASE "translate"
      end
    fun names_of u = case u of Var a => [a] | To (p, q) => names_of p @ names_of q | Forall (_, p) => names_of p | _ => []
  in
    (* ---- each formula has exactly one translation ---- *)
    val translation_is_formula = lemma (
      induct Tr [] (fn [a, b] => conj (new_fm a) (Meta ("Fm", [b])) | _ => raise Empty) (fn name => fn facts => fn _ =>
        case arguments Tr name of [u, u2] => D.conjI (new_form facts u) (form Fm (hd_formula :: facts) u2) | _ => raise Empty))
    fun learn th facts = case D.concl th of
        Meta ("Tr", ts) => let val both = mps (at ts translation_is_formula) [th] in th :: D.conjE1 both :: D.conjE2 both :: facts end
      | _ => th :: facts

    val translation_exists = lemma (
      induct Fn [] (fn [a] => ex "y'" (tr a y') | _ => raise Empty) (fn name => fn facts => fn hyps =>
        let
          val u = hd (arguments Fn name)
          fun go (a :: rest) (h :: hyps) facts pairs = obtain h (fn (b, tb) => go rest hyps (learn tb facts) ((a, Var b) :: pairs))
            | go _ _ facts pairs = D.exI "y'" (tr (code u) y') (code (star pairs u)) (translate pairs facts u)
        in go (names_of u) hyps facts [] end))

    val translation_unique = lemma (
      induct Tr [] (fn [a, b] => all "y'" (Imp (tr a y', eq b y')) | _ => raise Empty) (fn name => fn facts => fn hyps =>
        let
          val (u, u2) = case arguments Tr name of [u, u2] => (u, u2) | _ => raise Empty
          val goal = eq (code u2) y'
        in D.allI "y'" (discharge (tr (code u) y') (fn h =>
          cases Tr [] [u, Var y'] facts h goal (fn _ => fn prems => fn left =>
            let
              (* for each part a of u: its translation in u2 is equal to the one found in the case *)
              fun other a = case List.find (fn th => case D.concl th of Meta ("Tr", [b, _]) => a = b | _ => false) prems of
                  SOME th => (case D.concl th of Meta (_, [_, c]) => (c, th) | _ => raise BASE "unique") | NONE => raise BASE "unique"
              val eqs = ListPair.map (fn (a, h) => let val (c, th) = other a in mps (at [c] h) [th] end) (names_of u, hyps)
              val result = star (List.map (fn a => (a, Var (#1 (other a)))) (names_of u)) u
              val same = with_equations eqs (eq (code u2) (code result)) (fn Eq (a, _) => D.refl a | _ => raise BASE "unique")
            in case left of
                 [(_, _, e)] => D.subst "m!" (eq (code u2) (v "m!")) (sym e) same       (* e: y' = result *)
               | _ => raise BASE "translation_unique: the result" end))) end))

    (* ---- a formula of the old system is its own translation ---- *)
    val old_is_unchanged = lemma (
      induct Fm [] (fn [a] => conj (new_fm a) (tr a a) | _ => raise Empty) (fn name => fn facts => fn hyps =>
        let val u = hd (arguments Fm name)
            val facts = List.concat (List.map (fn h => [D.conjE1 h, D.conjE2 h]) hyps) @ facts
        in D.conjI (new_form facts u) (translate (List.map (fn a => (a, Var a)) (names_of u)) facts u) end))
    val d_unchanged =               (* d is a formula of the new system, and its own translation *)
      mps (at [v "d"] old_is_unchanged) [hd_formula]

    (* ---- the tools of the inductions below ---- *)
    (* k gets the translations of the formulas among the variables of the clause, and of d *)
    fun with_translations facts vars k =
      let
        fun go [] facts pairs = k facts pairs
          | go (a :: rest) facts pairs =
              if has facts (new_fm a) then
                obtain (mps (at [a] translation_exists) [find_fact facts (new_fm a)]) (fn (b, tb) => go rest (learn tb facts) ((a, Var b) :: pairs))
              else go rest facts pairs
      in go (names vars) (hd_formula :: D.conjE1 d_unchanged :: D.conjE2 d_unchanged :: facts) [(v "d", Logic.d)] end
    (* for every translation y' of u: goal y'. th proves it for the translation that star gives *)
    fun for_translation y (pairs, facts, u) goal th =
      let val x = case y of Free x => x | _ => raise BASE "for_translation"
      in D.allI x (discharge (tr (code u) y) (fn him =>
        let val e = mps (at [y] (mps (at [code u, code (star pairs u)] translation_unique) [translate pairs facts u])) [him]
        in rewrite "m!" (goal (v "m!")) e th end)) end
    (* the clause of the old relation r, for the translations; facts: its premises for them *)
    fun by_old (r : relation) name ps pairs facts =
      let
        val c = find_rule r name
        val {prems, ...} = put_rule (List.mapPartial (fn (Free x, u) => SOME (x, code u) | _ => NONE) pairs) c
        fun value x = case List.find (fn (a, _) => a = v x) pairs of SOME (_, u) => code u | NONE => v x
      in mps (use_rule r name ps (List.map value (#vars c)))
           (List.map (fn Rec us => find_fact facts (holds r ps (List.map code us)) | Cond f => find_fact facts f) prems) end
    fun unchanged_d i j facts =
      let val closed = mps (at [i] hd_closed) [find_fact facts (mem i w)]
      in mps (at [j, i, v "d"] Deduction.not_free_unchanged) [closed, find_fact facts (mem j w)] end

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
        in with_translations facts (variables_of Nn name) (fn facts => fn pairs =>
             for_translation y' (pairs, facts, u) (fn b => Meta ("Nf", [i, b]))
               (if name = "defined" then mps (at [i] hd_closed) [find_fact facts (mem i w)]
                else by_old Nf name [i] pairs (parts Nn name pairs facts hyps @ facts))) end)))
    (* th: i is not free in u *)
    fun not_free_too pairs facts i u th =
      mps (at [code (star pairs u)] (mps (at [i, code u] not_free_translates) [th])) [translate pairs facts u]

    (* ---- if j is free for i in x, then in its translation ---- *)
    val free_for_translates = lemma (D.allI "j" (D.allI "i" (induct Fr [j, i]
      (fn [a] => all "y'" (Imp (tr a y', Meta ("Ff", [j, i, y']))) | _ => raise Empty) (fn name => fn facts => fn hyps =>
        let val u = hd (arguments Fr name)
        in with_translations facts (variables_of Fr name) (fn facts => fn pairs =>
             for_translation y' (pairs, facts, u) (fn b => Meta ("Ff", [j, i, b]))
               (case name of
                  "defined" => D.conjE1 (unchanged_d i j facts)
                | "absent" => by_old Ff name [j, i] pairs (not_free_too pairs facts i u (find_fact facts (Meta ("Nf'", [i, code u]))) :: facts)
                | _ => by_old Ff name [j, i] pairs (parts Fr name pairs facts hyps @ facts))) end))))

    (* ---- if y is x[j/i], then the same holds for their translations ---- *)
    val substitution_translates = lemma (D.allI "j" (D.allI "i" (induct Sn [j, i]
      (fn [a, b] => all "y'" (Imp (tr a y', all "z'" (Imp (tr b z', Meta ("Su", [j, i, y', z']))))) | _ => raise Empty) (fn name => fn facts => fn hyps =>
        let val (u, u2) = case arguments Sn name of [u, u2] => (u, u2) | _ => raise Empty
        in with_translations facts (variables_of Sn name) (fn facts => fn pairs =>
             for_translation y' (pairs, facts, u) (fn a => all "z'" (Imp (tr (code u2) z', Meta ("Su", [j, i, a, z']))))
               (for_translation z' (pairs, facts, u2) (fn b => Meta ("Su", [j, i, code (star pairs u), b]))
                 (if name = "defined" then D.conjE2 (unchanged_d i j facts)
                  else by_old Su name [j, i] pairs (parts Sn name pairs facts hyps @ facts)))) end))))

    (* ---- the theorem: if x is provable in the new system, then its translation is provable in the old one ---- *)
    val every_proof_translates = lemma (induct Pn []
      (fn [a] => all "y'" (Imp (tr a y', pr y')) | _ => raise Empty) (fn name => fn facts => fn hyps =>
        let val u = hd (arguments Pn name)
        in with_translations facts (variables_of Pn name) (fn facts => fn pairs =>
             let
               val tr_of = fn a => translate pairs facts (Var a)
               (* the conditions of the axioms, for the translations *)
               fun carried th = case D.concl th of
                   Meta ("Nf'", [i, a]) => [not_free_too pairs facts i (Var a) th]
                 | Meta ("Ff'", [j, i, a]) => [mps (at [code (star pairs (Var a))] (mps (at [j, i, a] free_for_translates) [th])) [tr_of a]]
                 | Meta ("Su'", [j, i, a, b]) =>
                     [mps (at [code (star pairs (Var b))] (mps (at [code (star pairs (Var a))] (mps (at [j, i, a, b] substitution_translates) [th])) [tr_of a])) [tr_of b]]
                 | In (a, Free "s") => [mps (at [a, code (star pairs (Var a))] h_axioms) [th, tr_of a]]
                 | _ => []
             in for_translation y' (pairs, facts, u) pr
                  (if name = "unfold" orelse name = "fold" then #2 (#identity (Hilbert.logic Pr Fm facts) Logic.d)      (* (d -> d) *)
                   else by_old Pr name [] pairs (parts Pn name pairs facts hyps @ List.concat (List.map carried facts) @ facts)) end) end))
    val translated_theorem = lemma (generalise ["x", "y"] [Meta ("Pr'", [x]), tr x y]
      (mps (at [y] (mps (at [x] every_proof_translates) [D.assume (Meta ("Pr'", [x]))])) [D.assume (tr x y)]))
    (* so the name proves nothing new about the old formulas *)
    val nothing_new = lemma (generalise ["x"] [Meta ("Pr'", [x]), Meta ("Fm", [x])]
      (mps (at [x, x] translated_theorem) [D.assume (Meta ("Pr'", [x])), D.conjE2 (mps (at [x] old_is_unchanged) [D.assume (Meta ("Fm", [x]))])]))
  end
end;
