(* theory_chain/Stage00/workshop/class_terms/proof.ML: every proof in Stage04 becomes a proof in Stage03. Load after
   rules.ML. Untrusted: BASE checks each theorem. ../../../Stage04/THEOREM.md has the proof on paper. *)
structure Proof =
struct
  local
    open BaseLanguage BasePairs BaseInference Inductive Logic Hilbert Rules
    structure D = BaseTrees
    val (n', y', z', x', c', l', m') = (v "n'", v "y'", v "z'", P "x'", P "c'", P "l'", P "m'")
    val (i, k, s, x, y, z, e, n) = (v "i", v "k", v "s", P "x", P "y", P "z", P "e", v "n")
    val (i1, p1, q1, p2, q2, l1, m1, a1, b1, k1) = (v "i1", P "p1", P "q1", P "p2", P "q2", P "l1", P "m1", v "a1", v "b1", v "k1")
    val (F, T) = (Falsum, Nil)

    (* "there are x, y, ... with p": the values, and the proof of p for them; and back *)
    fun exs xs p = List.foldr (fn (x, p) => ex x p) p xs
    fun give [] _ _ th = th
      | give (x :: xs) p (u :: us) th = D.exI x (exs xs p) (code u) (give xs (subst [(x, code u)] p) us th)
      | give _ _ _ _ = raise Empty
    fun take 0 th f = f ([], th)
      | take n th f = obtain th (fn (x, h) => take (n - 1) h (fn (xs, h) => f (Var x :: xs, h)))
    fun clash (a, b) h = case solve [] [] (a, b, h) ([], []) of Clash bot => bot | _ => raise BASE "clash"

    (* ---- the names: for a formula n1, for a term any new name ---- *)
    fun named kind n = disj (conj (eq (code kind) (code F)) (eq n n1)) (conj (eq (code kind) (code T)) (new_name n))
    val name_of_formula = prove ["n"] [named F n] (fn facts => ground (discharge (eq (code F) (code T)) (clash (F, T)) :: facts) (eq n n1))
    val name_of_term = prove ["n"] [named T n] (fn facts => ground (discharge (eq (code T) (code F)) (clash (T, F)) :: facts) (new_name n))
    fun is_new facts n = conjs_intro [in_w facts n, find_fact facts (neg (mem n u)), apart facts n n0]
    fun name_1 () = ground [D.refl (code F), D.refl n1] (named F n1)
    fun name_term facts n = let val h = is_new facts n in ground [D.refl (code T), h] (named T n) end
    (* goal n, from goal n1, if n is the name for a formula *)
    fun for_formula hn n goal th = rewrite "m!" (goal (v "m!")) (sym (mps (at [n] name_of_formula) [hn])) th
    fun term_name hn n facts = grow (mps (at [n] name_of_term) [hn] :: facts)
    val tx = translates
  in
    (* ---- the arguments of the relations are expressions, formulas and lists ---- *)
    val translation_is_formula = lemma (induct Tx []
      (fn [k, n, x, y] => conj (is_a (Var k) (Var x)) (is_formula (Var y)) | _ => raise Empty)
      (fn name => fn facts => fn hyps =>
        let
          val facts = grow (List.concat (List.map (fn h => [D.conjE1 h, D.conjE2 h]) hyps) @ facts)
          val {vars, args, ...} = find_rule Tx name
          val ex_vars = List.map (Var o v) (#vars (find_rule Ex name))
        in case args of [_, _, _, y] => D.conjI (by facts Ex name [] ex_vars []) (form Fm facts y) | _ => raise Empty end))
    fun learn th facts =
      case D.concl th of
        Meta ("Tx", ts) => let val h = mps (at ts translation_is_formula) [th] in th :: D.conjE1 h :: D.conjE2 h :: facts end
      | _ => th :: facts
    val absent_is_expression = lemma (D.allI "i" (induct Nx [i] (fn [k, x] => is_a (Var k) (Var x) | _ => raise Empty)
      (fn name => fn facts => fn hyps =>
        let val (clause, vals) = case name of
                "bound" => ("forall", [Var i, p1]) | "bound_class" => ("class", [Var i, p1])
              | _ => (name, List.map (Var o v) (#vars (find_rule Nx name)))
        in by (hyps @ facts) Ex clause [] vals [] end)))
    val put_is_expression = lemma (D.allI "s" (D.allI "i" (induct Sx [s, i]
      (fn [k, x, y] => conjs [is_a (Var k) (Var x), is_a (Var k) (Var y), is_a T (Var s), mem i u] | _ => raise Empty)
      (fn name => fn facts => fn hyps =>
        let
          val parts = List.concat (List.map (split_conj 4) hyps)
          val facts = parts @ facts
          val (hs, hi) = (find_fact facts (is_a T (Var s)), find_fact facts (mem i u))
          val vals = List.map (Var o v)
          fun two (xs, ys) = (by facts Ex name [] (vals xs) [], by facts Ex name [] (vals ys) [])
          val (a, b) = case name of
              "absent" => let val th = mps (at [i, k1, code p1] absent_is_expression) [find_fact facts (absent i (Var k1) p1)] in (th, th) end
            | "here" => (by facts Ex "variable" [] [Var i] [], hs)
            | "member" => two (["a1", "b1"], ["a2", "b2"]) | "to" => two (["p1", "q1"], ["p2", "q2"])
            | _ => two (["i1", "p1"], ["i1", "p2"])
        in conjs_intro [a, b, hs, hi] end))))

    (* ---- every expression has a translation, and only one ---- *)
    (* the translation of a formula that is written out; for its names, it is among the facts *)
    fun translate_by special facts x =
      let
        fun find x = case List.find (fn th => case D.concl th of Meta ("Tx", [k, _, x2, _]) => k = code F andalso x2 = code x | _ => false) facts of
            SOME th => (case D.concl th of Meta (_, [_, _, _, y]) => (Var y, th) | _ => raise Empty) | NONE => raise BASE "translate: nothing known"
        fun formula x =
          case special (facts, formula) x of SOME found => found | NONE =>
          case x of
            Falsum => (x, by facts Tx "falsum" [] [] [])
          | To (p, q) => let val ((p', hp), (q', hq)) = (formula p, formula q) in (To (p', q'), by facts Tx "to" [] [p, q, p', q'] [hp, hq]) end
          | Forall (i, p) => let val (p', hp) = formula p in (Forall (i, p'), by facts Tx "forall" [] [Var i, p, p'] [hp]) end
          | Member (a, b) => atom (Var a, Var b)
          | Within (a, b) => atom (a, b)
          | _ => find x
        and atom (a, b) =
          let val ((p, hp), (q, hq)) = (term n1 a, term n2 b)
          in (translated_atom p q, by facts Tx "member" [] [a, b, p, q] [hp, hq]) end
        and term n t =
          case t of
            Var a => (same n0 (n, a), by facts Tx "variable" [] [Var n, Var a] [is_new facts n])
          | Abstract (i, p) => let val (p', hp) = formula p in (is_class n0 (n, i, p'), by facts Tx "class" [] [Var n, Var i, p, p'] [hp, is_new facts n]) end
          | _ => raise BASE "translate: no term"
      in formula x end
    val (p', q') = (P "p'", P "q'")
    val translated_and = prove ["p", "q", "p'", "q'"] [tx F n1 (P "p") p', tx F n1 (P "q") q'] (fn facts =>
      #2 (translate_by (fn _ => fn _ => NONE) (grow facts) (And (P "p", P "q"))))
    val translated_some = prove ["i", "p", "p'"] [mem i u, tx F n1 (P "p") p'] (fn facts =>
      #2 (translate_by (fn _ => fn _ => NONE) (grow facts) (some i (P "p"))))
    fun by_parts (facts, formula) x =
      case parts_of x of
        Both (p, q) =>
          let val ((p', hp), (q', hq)) = (formula p, formula q)
          in SOME (And (p', q'), mps (at (List.map code [p, q, p', q']) translated_and) [hp, hq]) end
      | Some (i, p) =>
          let val (p', hp) = formula p
          in SOME (some i p', mps (at [i, code p, code p'] translated_some) [find_fact facts (mem i u), hp]) end
      | Other => NONE
    fun translate facts x = translate_by by_parts facts x

    val translation_exists = lemma (induct Ex []
      (fn [k, x] => all "n'" (Imp (named (Var k) n', ex "y'" (tx (Var k) n' (Var x) (Var y')))) | _ => raise Empty)
      (fn name => fn facts => fn hyps => D.allI "n'" (
        let
          val [kind, x] = #args (find_rule Ex name)
          fun goal n = ex "y'" (tx kind n x (Var y'))
          fun result n y th = give ["y'"] (tx kind n x (Var y')) [y] th
          fun at_name h kind n hn = mps (at [n] h) [hn]
          val base = grow facts
          fun formula y th hn = for_formula hn n' goal (result n1 y th)
        in discharge (named kind n') (fn hn => case (name, hyps) of
             ("falsum", _) => formula Falsum (by base Tx "falsum" [] [] []) hn
           | ("member", [ha, hb]) =>
               take 1 (at_name ha T n1 (name_term base n1)) (fn ([p], hp) => take 1 (at_name hb T n2 (name_term base n2)) (fn ([q], hq) =>
                 formula (translated_atom p q) (by (hp :: hq :: base) Tx "member" [] [Var a1, Var b1, p, q] []) hn | _ => raise Empty) | _ => raise Empty)
           | ("to", [ha, hb]) =>
               take 1 (at_name ha F n1 (name_1 ())) (fn ([p], hp) => take 1 (at_name hb F n1 (name_1 ())) (fn ([q], hq) =>
                 formula (To (p, q)) (by (hp :: hq :: base) Tx "to" [] [p1, q1, p, q] []) hn | _ => raise Empty) | _ => raise Empty)
           | ("forall", [h]) =>
               take 1 (at_name h F n1 (name_1 ())) (fn ([p], hp) => formula (Forall (i1, p)) (by (hp :: base) Tx "forall" [] [Var i1, p1, p] []) hn | _ => raise Empty)
           | ("variable", _) =>
               let val facts = term_name hn n' facts
               in result n' (same n0 (n', i1)) (by facts Tx "variable" [] [Var n', Var i1] [is_new facts n']) end
           | (_, [h]) =>
               let val facts = term_name hn n' facts
               in take 1 (at_name h F n1 (name_1 ())) (fn ([p], hp) =>
                    result n' (is_class n0 (n', i1, p)) (by (hp :: facts) Tx "class" [] [Var n', Var i1, p1, p] [is_new facts n']) | _ => raise Empty) end
           | _ => raise Empty) end)))

    (* a variable is not the code of a class term *)
    fun not_both facts goal (i, p, e) =       (* e: a = the code of {i | p}, or the other way; a is in u *)
      let
        val c = code (Abstract (i, p))
        val e = if #2 (sides e) = c then e else sym e
        val inside = rewrite "m!" (mem (v "m!") u) e (find_fact facts (mem (#1 (sides e)) u))
      in absurd goal (D.impE (mps (at [i, code p] (D.assume no_class_is_a_variable)) [find_fact facts (mem i u), find_fact facts (is_a F p)]) inside) end
    fun class_side (s, r, e) = case (s, r) of
        (Abstract (i, p), _) => SOME (i, p, e) | (_, Abstract (i, p)) => SOME (i, p, e) | _ => NONE

    val translation_unique = lemma (induct Tx []
      (fn [k, n, x, y] => all "z'" (Imp (Meta ("Tx", [k, n, x, z']), eq y z')) | _ => raise Empty)
      (fn name => fn facts => fn hyps =>
        let
          val (kind, m, x, y) = case #args (find_rule Tx name) of [a, b, c, d] => (a, b, c, d) | _ => raise Empty
          val goal = eq (code y) z'
          val facts = List.foldl (fn (th, fs) => learn th fs) facts facts
        in D.allI "z'" (discharge (tx kind (code m) x (Var z')) (fn h => cases Tx [] [kind, m, x, Var z'] facts h goal (fn _ => fn prems => fn left =>
             let val known = List.foldl (fn (th, fs) => learn th fs) facts prems
                 val inside_u = List.filter (fn th => case D.concl th of In (Abs _, s) => s = u | _ => false) prems
             in case (inside_u, List.mapPartial class_side (List.filter (fn (s, r, _) => s <> Var z') left)) of
                  (th :: _, _) =>       (* the clause for a variable, but x is a class term *)
                    absurd goal (D.impE (mps (at [i1, code p1] (D.assume no_class_is_a_variable)) [find_fact known (mem i1 u), find_fact known (is_a F p1)]) th)
                | (_, c :: _) => not_both known goal c
                | _ =>
                    let
                      val (_, result, e) = List.last left
                      val eqs = List.map (fn h => case D.concl h of
                            All (Imp (Meta (_, [k, n, a, _]), _)) =>
                              (case List.find (fn th => case D.concl th of Meta ("Tx", [k', n', a', _]) => k = k' andalso n = n' andalso a = a' | _ => false) prems of
                                 SOME th => (case D.concl th of Meta (_, [_, _, _, c]) => mps (at [c] h) [th] | _ => raise Empty)
                               | NONE => raise BASE "unique: no premise")
                          | _ => raise Empty) hyps
                      val same = with_equations eqs (eq (code y) (code result)) (fn Eq (a, _) => D.refl a | _ => raise Empty)
                    in D.subst "m!" (eq (code y) (v "m!")) (sym e) same end
             end))) end))
    (* from two translations y and z of the same expression, and a fact about y: the same about z. goal: with a hole *)
    fun carry goal ty tz th =
      case (D.concl ty, D.concl tz) of
        (Meta (_, ts), Meta (_, [_, _, _, z])) => rewrite "m!" (goal (P "m!")) (mps (at [z] (mps (at ts translation_unique) [ty])) [tz]) th
      | _ => raise Empty
    fun translation_of facts p f =            (* p: a name for a formula. f gets its translation *)
      take 1 (mps (at [n1] (mps (at [code F, code p] translation_exists) [find_fact facts (is_a F p)])) [name_1 ()])
        (fn ([y], h) => f (y, learn h facts) | _ => raise Empty)

    (* ---- a variable that is not free in x is not free in its translation; nor are the new names ---- *)
    val absent_exists = lemma (D.allI "i" (induct Nx [i]
      (fn [k, x] => all "n'" (Imp (named (Var k) n', ex "y'" (conj (tx (Var k) n' (Var x) (Var y')) (not_free i (Var y'))))) | _ => raise Empty)
      (fn name => fn facts => fn hyps => D.allI "n'" (
        let
          val [kind, x] = #args (put_rule [("i", i)] (find_rule Nx name))
          fun body n = conj (tx kind n x (Var y')) (not_free i (Var y'))
          fun result facts n = let val (y, th) = (case kind of
                  Falsum => translate facts x
                | _ => raise Empty) in give ["y'"] (body n) [y] (D.conjI th (nf facts i y)) end
          fun term facts y clause vals = give ["y'"] (body n') [y] (D.conjI (by facts Tx clause [] vals [is_new facts n']) (nf facts i y))
          fun formula hn th = for_formula hn n' (fn n => ex "y'" (body n)) th
          fun use h n hn f = take 1 (mps (at [n] h) [hn]) (fn ([y], h) => f (y, fn facts => D.conjE2 h :: learn (D.conjE1 h) facts) | _ => raise Empty)
          val facts = grow facts
        in discharge (named kind n') (fn hn => case (name, hyps) of
             ("falsum", _) => formula hn (result facts n1)
           | ("member", [ha, hb]) => use ha n1 (name_term facts n1) (fn (p, fa) => use hb n2 (name_term facts n2) (fn (q, fb) =>
               let val facts = fa (fb facts) val y = translated_atom p q
               in formula hn (give ["y'"] (body n1) [y] (D.conjI (by facts Tx "member" [] [Var a1, Var b1, p, q] []) (nf facts i y))) end))
           | ("to", [ha, hb]) => use ha n1 (name_1 ()) (fn (_, fa) => use hb n1 (name_1 ()) (fn (_, fb) => formula hn (result (fa (fb facts)) n1)))
           | ("bound", _) => translation_of facts p1 (fn (_, facts) => formula hn (result facts n1))
           | ("forall", [h]) => use h n1 (name_1 ()) (fn (_, f) => formula hn (result (f facts) n1))
           | ("variable", _) => let val facts = term_name hn n' facts in term facts (same n0 (n', i1)) "variable" [Var n', Var i1] end
           | ("bound_class", _) =>
               let val facts = term_name hn n' facts
               in translation_of facts p1 (fn (q, facts) => term facts (is_class n0 (n', i, q)) "class" [Var n', Var i, p1, q]) end
           | (_, [h]) =>
               let val facts = term_name hn n' facts
               in use h n1 (name_1 ()) (fn (q, f) =>
                    let
                      val facts = f facts
                      val y = is_class n0 (n', i1, q)
                      val goal = not_free i y                              (* also if i1 is i: then it is bound *)
                      val other = D.assume (neg goal)
                      val differs = discharge (eq i1 i) (fn e => D.impE other (rewrite "m!" (not_free (v "m!") y) e (nf facts i1 y)))
                    in term (D.raa goal (D.impE other (nf (differs :: facts) i y)) :: facts) y "class" [Var n', Var i1, p1, q] end) end
           | _ => raise Empty) end))))
    val absent_in_translation = prove ["i", "k", "n", "x", "y"] [absent i (Var k) x, named (Var k) n, tx (Var k) n x y] (fn [ha, hn, ht] =>
      take 1 (mps (at [n] (mps (at [i, k, code x] absent_exists) [ha])) [hn]) (fn ([_], h) =>
        carry (not_free i) (D.conjE1 h) ht (D.conjE2 h) | _ => raise Empty) | _ => raise Empty)

    val new_names = [n1, n2, n3]
    (* m may be free only in the translation of a term with the name m *)
    fun other_name k m n = disj (eq k (code F)) (differ m n)
    fun use_new facts k n (h :: more) =
          h :: List.mapPartial (fn (th, m) =>
            if k = code F then SOME (D.impE th (ground [D.refl k] (other_name k m n)))
            else if m = n then NONE else SOME (D.impE th (ground [apart facts m n] (other_name k m n)))) (ListPair.zip (more, new_names))
      | use_new _ _ _ [] = raise Empty
    val new_names_in_translation = lemma (D.allI "i" (induct Tx []
      (fn [k, n, x, y] => Imp (mem i u, conjs (Meta ("Ff", [n3, i, y]) :: List.map (fn m => Imp (other_name k m n, not_free m (Var y))) new_names)) | _ => raise Empty)
      (fn name => fn facts => fn hyps =>
        let val (k, m, y) = case #args (find_rule Tx name) of [k, Var m, _, y] => (code k, m, y) | _ => raise Empty
        in discharge (mem i u) (fn hi =>
          let
            val facts = grow (hi :: List.foldl (fn (th, fs) => learn th fs) facts facts)
            val parts = List.mapPartial (fn Rec us => SOME us | _ => NONE) (#prems (find_rule Tx name))
            val facts = List.concat (ListPair.map (fn (h, k :: n :: _) => use_new facts (code k) (code n) (split_conj 4 (D.impE h hi)) | _ => raise Empty) (hyps, parts)) @ facts
            fun other n h = if k = code F then [] else [ground [discharge (eq (code T) (code F)) (clash (T, F)), h] (differ n m)]
          in conjs_intro (ff facts (n3, i) y :: List.map (fn n => discharge (other_name k n m) (fn h => nf (other n h @ facts) n y)) new_names) end) end)))
    (* what follows for the translation y of a formula, or of a term with the name n *)
    fun new_facts facts i ty =
      case D.concl ty of
        Meta (_, [k, n, x, y]) => use_new facts k n (split_conj 4 (mps (at [k, n, x, y] (at [i] new_names_in_translation)) [ty, find_fact facts (mem i u)]))
      | _ => raise Empty

    fun run_nil facts a = #run (logic facts Nil) a
    val no_assumption = by [] Ls "nil" [] [] []
    (* n3 is not free in y: then y[n3/i] and so on. th: not_free i y *)
    fun stays facts j i y =                    (* i is not free in y: j is free for i in y, and y[j/i] is y *)
      let val th = mps (at [j, i, code y] Deduction.not_free_unchanged) [find_fact facts (not_free i y), in_w facts j]
      in [D.conjE1 th, D.conjE2 th] end

    (* ---- each term s has a translation e for the name n3, there is such a class n3, and from e follows for each other
            name n: (n = n3) exactly if n is s ---- *)
    fun same_as_n3 e n z = eqv (Cons (e, Nil)) (same n0 (n, n3)) z
    fun names_for s e = all "n'" (imps [new_name n', differ n' n3] (ex "z'" (conj (tx T n' s (Var z')) (same_as_n3 e n' (Var z')))))
    fun described s e = conjs [tx T n3 s e, sl Nil (some n3 e), names_for s e]
    val terms_are_described = lemma (induct Ex []
      (fn [k, x] => Imp (eq k (code T), ex "c'" (described (Var x) c')) | _ => raise Empty)
      (fn name => fn facts => fn _ =>
        let
          val [kind, s] = #args (find_rule Ex name)
          val goal = ex "c'" (described s c')
          (* n is s: (all z ((z in n) iff x)) *)
          fun describe facts (z, x) by_name exists =
            let
              val e = given_by z x n3
              fun for_name facts n =
                D.conjI (by_name facts n) (mps (at [n, n3, z, code x] given_the_same)
                  ([form Fm facts x] @ List.map (in_w facts) [z, n, n3] @ [apart facts z n, apart facts z n3, apart facts n0 n, apart facts n0 n3]))
              val names = D.allI "n'" (generalise [] [new_name n', differ n' n3] (
                let val facts = grow (D.assume (new_name n') :: D.assume (differ n' n3) :: facts)
                in give ["z'"] (conj (tx T n' s (Var z')) (same_as_n3 e n' (Var z'))) [given_by z x n'] (for_name facts n') end))
            in give ["c'"] (described s c') [e] (conjs_intro [by_name facts n3, exists, names]) end
        in discharge (eq (code kind) (code T)) (fn h =>
             if kind = F then absurd goal (clash (F, T) h) else
             let val facts = grow facts in
               if name = "variable" then
                 let
                   val x = Member (n0, i1)
                   val e = same n0 (n3, i1)
                   val here = same n0 (i1, i1)
                   val th = run_nil facts (Ap (to_exists facts Nil (i1, n3) e, Step (here, mps (at [n0, i1] reflexive) [in_w facts n0, in_w facts i1])))
                 in describe facts (n0, x) (fn facts => fn n => by facts Tx "variable" [] [Var n, Var i1] [is_new facts n]) (#2 th) end
               else translation_of facts p1 (fn (q, facts) =>
                 let
                   val facts = new_facts facts i1 (find_fact facts (tx F n1 p1 q)) @ facts
                   val x = And (is_set n0 i1, q)
                   val exists = mps (at [n3, i1, n0, code q] (D.assume comprehension))
                     (List.map (in_w facts) [n3, i1, n0] @ [apart facts n3 i1, apart facts n0 i1, form Fm facts q, find_fact facts (not_free n3 q)])
                 in describe facts (i1, x) (fn facts => fn n => by facts Tx "class" [] [Var n, Var i1, p1, q] [is_new facts n])
                      (lift Nil (some n3 (given_by i1 x n3)) exists) end)
             end) end))

    (* ---- Lemma 2: x2 is x[s/i]. From "n3 is s" follows (y[n3/i] iff z), for the translations y of x and z of x2 ---- *)
    val u' = P "u'"
    fun formula_of hu = case D.concl hu of                (* y[n3/i] is a formula *)
        Meta (_, [j, i, y, z]) => D.conjE2 (mps (at [y, z] (at [j, i] Deduction.substitution_is_formula)) [hu]) | _ => raise Empty
    val translated_put = lemma (D.allI "s" (D.allI "i" (D.allI "e" (
      let
        val given = [tx T n3 (Var s) e, names_for (Var s) e]
        val l = Cons (e, Nil)
        fun body kind n x x2 = conjs [tx kind n x (Var y'), tx kind n x2 (Var z'), Meta ("Su", [n3, i, y', code u']), eqv l u' (Var z')]
        fun goal kind n x x2 = exs ["y'", "z'", "u'"] (body kind n x x2)
      in induct Sx [s, i]
        (fn [k, x, x2] => imps given (all "n'" (imps [named (Var k) n', differ n' n3] (goal (Var k) n' (Var x) (Var x2)))) | _ => raise Empty)
        (fn name => fn facts => fn hyps => generalise [] given (D.allI "n'" (
          let
            val (kind, x, x2) = case #args (put_rule [("s", s), ("i", i)] (find_rule Sx name)) of [a, b, c] => (a, b, c) | _ => raise Empty
            val given = List.map D.assume given
            val (hn, hne) = (D.assume (named kind n'), D.assume (differ n' n3))
            val facts = learn (List.hd given) (given @ grow facts)
            val facts = new_facts facts i (List.hd given) @ facts
            val hyps = List.map (fn h => mps h given) hyps
            fun use h kind n f =
              take 3 (mps (at [n] h) [if kind = F then name_1 () else name_term facts n, apart facts n n3]) (fn ([y, z, u], h) =>
                (case split_conj 4 h of [hy, hz, hu, he] => f ((y, z, u), fn facts => hu :: he :: formula_of hu :: new_facts (learn hy (learn hz facts)) i hy @ learn hy (learn hz facts)) | _ => raise Empty) | _ => raise Empty)
            fun result facts n (y, hy) (z, hz) =
              let val (u, hu) = su facts (n3, i) y
              in give ["y'", "z'", "u'"] (body kind n x x2) [y, z, u] (conjs_intro [hy, hz, hu, congruent facts l (u, z)]) end
            fun formula th = for_formula hn n' (fn n => goal kind n x x2) th
            (* i1 is not free in e *)
            fun quantified facts =
              mps (at [i1, code T, n3, s, code e] absent_in_translation)
                [find_fact facts (absent i1 T (Var s)), name_term facts n3, find_fact facts (tx T n3 (Var s) e)] :: facts
          in generalise [] [D.concl hn, D.concl hne] (case (name, hyps) of
               ("absent", _) =>
                 take 1 (mps (at [n'] (mps (at [i, k1, code p1] absent_exists) [find_fact facts (absent i (Var k1) p1)])) [hn]) (fn ([y], h) =>
                   let val hy = D.conjE1 h
                       val facts = D.conjE2 h :: learn hy facts
                   in result (stays facts n3 i y @ facts) n' (y, hy) (y, hy) end | _ => raise Empty)
             | ("here", _) =>
                 let val facts = term_name hn n' facts
                 in take 1 (mps (at [n'] (List.nth (given, 1))) [is_new facts n', hne]) (fn ([z], h) =>
                      result (D.conjE2 h :: learn (D.conjE1 h) facts) n' (same n0 (n', i), by facts Tx "variable" [] [Var n', Var i] [is_new facts n']) (z, D.conjE1 h) | _ => raise Empty) end
             | ("member", [ha, hb]) => use ha T n1 (fn ((p, p', _), fa) => use hb T n2 (fn ((q, q', _), fb) =>
                 let val facts = fa (fb facts)
                 in formula (result facts n1 (translated_atom p q, by facts Tx "member" [] [Var a1, Var b1, p, q] [])
                      (translated_atom p' q', by facts Tx "member" [] [Var (v "a2"), Var (v "b2"), p', q'] [])) end))
             | ("to", [ha, hb]) => use ha F n1 (fn (_, fa) => use hb F n1 (fn (_, fb) =>
                 let val facts = fa (fb facts)
                 in formula (result facts n1 (translate facts x) (translate facts x2)) end))
             | ("forall", [h]) => use h F n1 (fn (_, f) =>
                 let val facts = quantified (f facts) in formula (result facts n1 (translate facts x) (translate facts x2)) end)
             | (_, [h]) => use h F n1 (fn ((q, q', _), f) =>
                 let
                   val facts = quantified (f (term_name hn n' facts))
                   fun class p q = (is_class n0 (n', i1, q), by facts Tx "class" [] [Var n', Var i1, p, q] [is_new facts n'])
                 in result facts n' (class p1 q) (class p2 q') end)
             | _ => raise Empty) end))) end))))

    (* ---- (all i p) -> p[s/i] ---- *)
    val instantiation = prove ["s", "i", "x", "x2", "y", "z"] [put s i F x (P "x2"), tx F n1 x y, tx F n1 (P "x2") z] (fn facts =>
      let
        val [hp, hy, hz] = facts
        val [_, _, hs, hi] = split_conj 4 (mps (at [s, i, code F, code x, v "x2"] put_is_expression) [hp])
        val facts = grow (hs :: hi :: facts)
        fun f y z = To (Forall (i, y), z)
      in take 1 (mps (at [code T, s] terms_are_described) [hs, D.refl (code T)]) (fn ([e], h) =>
           let val [he, some_n3, names] = split_conj 3 h
               val facts = learn he facts
               val th = mps (at [code F, code x, v "x2"] (at [s, i, code e] translated_put)) [hp, he, names]
           in take 3 (mps (at [n1] th) [name_1 (), apart facts n1 n3]) (fn ([y1, z1, u1], h) =>
                let
                  val [ty, tz, hu, eq] = split_conj 4 h
                  val facts = learn ty (learn tz (hu :: facts))
                  val facts = new_facts facts i ty @ new_facts facts i tz @ facts
                  val l = Cons (e, Nil)
                  val every = Forall (i, y1)
                  val fu = formula_of hu
                  val facts = fu :: facts
                  val {lam, run, by_clause, ...} = logic facts l
                  val inst = Step (To (every, u1), by_clause "instantiation" [i, n3, code y1, code u1]
                    [in_w facts i, in_w facts n3, form Fm facts y1, fu, ff facts (n3, i) y1, hu])
                  val th = run (lam (1, every) (Ap (Step (To (u1, z1), D.conjE1 eq), Ap (inst, Assumed (1, every)))))
                  val from_e = from_exists facts Nil n3 (discharged facts Nil e th)
                  val th = #2 (run_nil facts (Ap (from_e, Step (some n3 e, some_n3))))
                in carry (fn a => sl Nil (f a z)) ty hy (carry (fn a => sl Nil (f y1 a)) tz hz th) end | _ => raise Empty) end | _ => raise Empty) end)

    (* ---- without class terms: the translation is equivalent to the formula ---- *)
    val translated_member = prove ["i", "k"] [mem i u, mem k u] (fn facts =>
      let
        val facts = grow facts
        val (e, inner) = (same n0 (n1, i), And (same n0 (n2, k), Member (n1, n2)))
        val (m, h1) = at_point facts (n2, k) (Member (n1, n2))
        val (goal, h2) = at_point facts (n1, i) m
        val whole = some n1 (And (e, some n2 inner))
      in follow facts Nil (whole, some n1 (And (e, m)), goal) (congruent (h1 :: facts) Nil (whole, some n1 (And (e, m)))) h2 end)
    val old_formulas = lemma (induct Ol []
      (fn [x] => conjs [is_a F (Var x), is_formula (Var x), ex "y'" (conj (tx F n1 (Var x) (Var y')) (eqv Nil (Var y') (Var x)))] | _ => raise Empty)
      (fn name => fn facts => fn hyps =>
        let
          val [x] = #args (find_rule Ol name)
          val hyps = List.map (split_conj 3) hyps
          val facts = List.concat (List.map (fn h => List.take (h, 2)) hyps) @ grow facts
          fun known [] facts f = f facts
            | known (h :: hs) facts f = take 1 (List.nth (h, 2)) (fn (_, h) => known hs (D.conjE2 h :: learn (D.conjE1 h) facts) f)
          val here = case name of
              "member" => by facts Ex "member" [] [Var i1, Var k1] [by facts Ex "variable" [] [Var i1] [], by facts Ex "variable" [] [Var k1] []]
            | _ => by facts Ex name [] (List.map (Var o v) (#vars (find_rule Ex name))) []
        in conjs_intro [here, form Fm facts x, known hyps facts (fn facts =>
             let
               val facts = here :: facts
               val (y, h) = translate facts x
               val same = if name = "member" then mps (at [i1, k1] translated_member) (List.map (find_fact facts) [mem i1 u, mem k1 u])
                          else congruent facts Nil (y, x)
             in give ["y'"] (conj (tx F n1 x (Var y')) (eqv Nil (Var y') x)) [y] (D.conjI h same) end)] end))

    (* ---- (i in {i | p}) iff (i is a set and p). In small steps about names, because the formulas are long ---- *)
    (* if there is a class n with c, and c gives (m iff b), then "there is n with c, and m" is b *)
    val there_is_one = prove ["n", "x", "y", "z"]
      [mem n w, is_formula z, is_formula x, is_formula y, not_free n y, sl Nil (To (z, both_ways (x, y))), sl Nil (some n z)] (fn facts =>
      let
        val known = find_fact facts
        fun unchanged p = let val th = mps (at [code p] (mps (at [n] Replacement.replaced_by_itself) [known (mem n w)])) [known (is_formula p)] in [D.conjE1 th, D.conjE2 th] end
        val facts = unchanged z @ unchanged x @ facts
        val (c, m, b) = (z, x, y)
        val with_c = And (c, m)
        val {lam, run, ...} = logic facts Nil
        val (first, second, pair) = and_steps facts Nil (c, m)
        val from_c = Step (To (c, both_ways (m, b)), known (sl Nil (To (c, both_ways (m, b)))))
        val h = Assumed (1, with_c)
        val (use, _) = of_iff facts Nil (m, b) (Ap (from_c, Ap (first, h)))
        val there = run (from_exists facts Nil n (run (lam (1, with_c) (Ap (use, Ap (second, h))))))
        val (_, back) = of_iff facts Nil (m, b) (Ap (from_c, Assumed (1, c)))
        val inner = run (lam (1, c) (lam (2, b) (Ap (to_exists facts Nil (n, n) with_c, Ap (Ap (pair, Assumed (1, c)), Ap (back, Assumed (2, b)))))))
        val back = run (Ap (from_exists facts Nil n inner, Step (some n c, known (sl Nil (some n c)))))
      in D.conjI (#2 there) (#2 back) end)
    (* y: the translation of p. "There is n2 that is {i | p}, and (i in n2)" is "i is a set, and y" *)
    val in_the_class = prove ["i", "y"] [mem i u, is_formula y, not_free n2 y] (fn facts =>
      let
        val facts = grow facts
        val c = is_class n0 (n2, i, y)
        val (m, b) = (Member (i, n2), And (is_set n0 i, y))
        val exists = mps (at [n2, i, n0, code y] (D.assume comprehension))
          (List.map (in_w facts) [n2, i, n0] @ [apart facts n2 i, apart facts n0 i, form Fm facts y, nf facts n2 y])
      in mps (at [n2, code m, code b, code c] there_is_one)
           ([in_w facts n2] @ List.map (form Fm facts) [c, m, b] @ [nf facts n2 b, #2 (run_nil facts (itself facts Nil i (both_ways (m, b)))), lift Nil (some n2 c) exists]) end)
    (* the same with n1 = i: the translation of (i in {i | p}) *)
    val translated_in_the_class = prove ["i", "y"] [mem i u, is_formula y, not_free n1 y, not_free n2 y] (fn facts =>
      let
        val facts = grow facts
        val c = is_class n0 (n2, i, y)
      in #2 (at_point (stays facts i n1 y @ facts) (n1, i) (some n2 (And (c, Member (n1, n2))))) end)
    (* "i is a set", with another bound variable, and translated *)
    val renamed_set = prove ["i", "k"] [mem i u, mem k u, differ k i] (fn facts =>
      let
        val facts = grow facts
        fun rename a b = #2 (run_nil facts (from_exists facts Nil a (run_nil facts (to_exists facts Nil (a, b) (Member (i, b))))))
      in D.conjI (rename n0 k) (rename k n0) end)
    fun set_translated i k = some k (translated_atom (same n0 (n1, i)) (same n0 (n2, k)))
    val translated_set = prove ["i", "k"] [mem i u, mem k u, differ k i] (fn facts =>
      let
        val facts = grow facts
        val member = mps (at [i, k] translated_member) [find_fact facts (mem i u), find_fact facts (mem k u)]
      in follow facts Nil (is_set n0 i, is_set k i, set_translated i k) (mps (at [i, k] renamed_set) (List.map (find_fact facts) [mem i u, mem k u, differ k i]))
           (congruent (turn member :: facts) Nil (is_set k i, set_translated i k)) end)
    (* x iff x2, x2 iff (z and y), z iff z2: so x iff (z2 and y) *)
    val joined = prove ["x", "x2", "y", "z", "z2"] (List.map is_formula [x, P "x2", y, P "z", P "z2"] @
        [eqv Nil x (P "x2"), eqv Nil (P "x2") (And (P "z", y)), eqv Nil (P "z") (P "z2")]) (fn facts =>
      let
        val (x2, z, z2) = (P "x2", P "z", P "z2")
        val known = find_fact facts
        val th = follow facts Nil (x, x2, And (z, y)) (known (eqv Nil x x2)) (known (eqv Nil x2 (And (z, y))))
        val th = follow facts Nil (x, And (z, y), And (z2, y)) th (congruent facts Nil (And (z, y), And (z2, y)))
      in #2 (iff_of facts Nil (x, And (z2, y)) th) end)
    val class_term = prove ["i", "k", "x", "y"] [mem i u, mem k u, differ k i, tx F n1 x y] (fn facts =>
      let
        val hy = List.last facts
        val facts = learn hy (grow facts)
        val facts = new_facts facts i hy @ facts
        val known = find_fact facts
        val whole = both_ways (atom (Var i, Abstract (i, x)), And (is_set k i, x))
        val (z, hz) = translate facts whole
        val c = is_class n0 (n2, i, y)
        val left = some n1 (And (same n0 (n1, i), some n2 (And (c, Member (n1, n2)))))
        val middle = some n2 (And (c, Member (i, n2)))
        val formulas = [left, middle, y, is_set n0 i, set_translated i k]
        val th = mps (at (List.map code formulas) joined) (List.map (form Fm facts) formulas @
          [mps (at [i, code y] translated_in_the_class) (List.map known [mem i u, is_formula y, not_free n1 y, not_free n2 y]),
           mps (at [i, code y] in_the_class) (List.map known [mem i u, is_formula y, not_free n2 y]),
           mps (at [i, k] translated_set) (List.map known [mem i u, mem k u, differ k i])])
      in give ["z'"] (conj (tx F n1 whole (Var z')) (sl Nil (Var z'))) [z] (D.conjI hz th) end)

    (* ---- lists ---- *)
    val list_translation_exists = lemma (induct Lx [] (fn [l] => ex "m'" (list_translates (Var l) m') | _ => raise Empty)
      (fn name => fn facts => fn hyps => case hyps of
         [h] => translation_of facts p1 (fn (y, facts) => take 1 h (fn ([m], h) =>
           give ["m'"] (list_translates (Cons (p1, l1)) m') [Cons (y, m)] (by (h :: facts) Tl "cons" [] [p1, y, l1, m] []) | _ => raise Empty))
       | _ => give ["m'"] (list_translates Nil m') [Nil] (by facts Tl "nil" [] [] [])))
    val translation_is_list = lemma (induct Tl [] (fn [l, m] => conj (is_list4 (Var l)) (is_list (Var m)) | _ => raise Empty)
      (fn name => fn facts => fn hyps => case hyps of
         [h] => let val facts = D.conjE1 h :: D.conjE2 h :: List.foldl (fn (th, fs) => learn th fs) facts facts
                in D.conjI (by facts Lx "cons" [] [p1, l1] []) (by facts Ls "cons" [] [p2, m1] []) end
       | _ => D.conjI (by facts Lx "nil" [] [] []) no_assumption))
    fun learn_list th facts =
      case D.concl th of
        Meta (_, ts) => let val h = mps (at ts translation_is_list) [th] in th :: D.conjE1 h :: D.conjE2 h :: facts end | _ => raise Empty
    val occurring_is_formula = lemma (induct Ox [] (fn [x, _] => is_a F (Var x) | _ => raise Empty)
      (fn _ => fn facts => fn hyps => case hyps of [h] => h | _ => find_fact facts (is_a F p1)))
    val occurs_translated = lemma (induct Ox []
      (fn [x, l] => alls ["m'", "y'"] (imps [list_translates (Var l) m', tx F n1 (Var x) (Var y')] (occurs_in (Var y') m')) | _ => raise Empty)
      (fn name => fn facts => fn hyps =>
        let val [x, l] = #args (find_rule Ox name)
            val hs = [list_translates l m', tx F n1 x (Var y')]
            val [hl, hy] = List.map D.assume hs
            val goal = occurs_in (Var y') m'
        in generalise ["m'", "y'"] hs (cases Tl [] [l, m'] facts hl goal (fn _ => fn prems => fn left =>
             let
               val (_, whole, e) = List.last left
               val (q, m) = case whole of Cons (q, m) => (q, m) | _ => raise Empty
               val parts = List.filter (fn th => case D.concl th of Meta _ => true | _ => false) prems
               val hq = valOf (List.find (fn th => case D.concl th of Meta ("Tx", _) => true | _ => false) parts)
               val hm = valOf (List.find (fn th => case D.concl th of Meta ("Tl", _) => true | _ => false) parts)
               val known = learn hq (learn_list hm (learn hy (prems @ facts)))
               val th = case hyps of
                   [h] => by known Oc "later" [] [Var y', q, m] [mps (at [code m, y'] h) [hm, hy]]
                 | _ => carry (fn a => occurs_in a whole) hq hy (by known Oc "here" [] [q, m] [])
             in rewrite "m!" (occurs_in (Var y') (P "m!")) (sym e) th end)) end))
    val translated_occurs = lemma (induct Tl []
      (fn [l, m] => all "y'" (Imp (occurs_in (Var y') (Var m), ex "x'" (conj (occurs4 x' (Var l)) (tx F n1 x' (Var y'))))) | _ => raise Empty)
      (fn name => fn facts => fn hyps =>
        let val [l, m] = #args (find_rule Tl name)
            fun body y = conj (occurs4 x' l) (tx F n1 x' y)
            val goal = ex "x'" (body (Var y'))
        in D.allI "y'" (discharge (occurs_in (Var y') m) (fn ho => case hyps of
             [h] =>
               let val facts = List.foldl (fn (th, fs) => case D.concl th of Meta ("Tl", _) => learn_list th fs | _ => learn th fs) facts facts
               in cases Oc [] [Var y', m] facts ho goal (fn name => fn prems => fn left =>
                    if name = "later" then
                      take 1 (mps (at [y'] h) [find_fact prems (occurs_in (Var y') m1)]) (fn ([x], h) =>
                        give ["x'"] (body (Var y')) [x] (D.conjI (by (D.conjE1 h :: learn (D.conjE2 h) facts) Ox "later" [] [x, p1, l1] []) (D.conjE2 h)) | _ => raise Empty)
                    else case left of
                      (_, _, e) :: _ =>
                        let val e = if #1 (sides e) = y' then sym e else e
                        in rewrite "m!" (ex "x'" (body (P "m!"))) e (give ["x'"] (body p2) [p1] (D.conjI (by facts Ox "here" [] [p1, l1] []) (find_fact facts (tx F n1 p1 p2)))) end
                    | [] => raise BASE "translated_occurs") end
           | _ => nothing_in_nil (Var y') ho goal)) end))

    (* ---- the theorem ---- *)
    val provable_is_formula = lemma (induct Qx [] (fn [l, x] => conj (is_list4 (Var l)) (is_a F (Var x)) | _ => raise Empty)
      (fn name => fn facts => fn hyps =>
        let
          val [l, x] = #args (find_rule Qx name)
          val hyps = List.map (fn h => (D.conjE1 h, D.conjE2 h)) hyps
          val facts = List.concat (List.map (fn (a, b) => [a, b]) hyps) @ facts
        in case name of
             "stage03" => D.conjI (find_fact facts (is_list4 l)) (D.conjE1 (mps (at [code x] old_formulas) [find_fact facts (old x)]))
           | "instantiation" =>
               let val parts = split_conj 4 (mps (at [a1, i1, code F, code p1, code q1] put_is_expression) [find_fact facts (put a1 i1 F p1 q1)])
               in D.conjI (find_fact facts (is_list4 l)) (is_expression (parts @ facts) F x) end
           | "quantified_implication" =>
               let val th = mps (at [i1, code F, code p1] absent_is_expression) [find_fact facts (absent i1 F p1)]
               in D.conjI (find_fact facts (is_list4 l)) (is_expression (th :: facts) F x) end
           | "assumption" => D.conjI (find_fact facts (is_list4 l)) (mps (at [code p1, code l1] occurring_is_formula) [find_fact facts (occurs4 p1 l1)])
           | "mp" => cases Ex [] [F, To (p1, q1)] facts (find_fact facts (is_a F (To (p1, q1)))) (conj (is_list4 l) (is_a F x))
               (fn _ => fn prems => fn _ => D.conjI (find_fact facts (is_list4 l)) (find_fact prems (is_a F x)))
           | "discharge" => cases Lx [] [Cons (p1, l1)] facts (find_fact facts (is_list4 (Cons (p1, l1)))) (conj (is_list4 l) (is_a F x))
               (fn _ => fn prems => fn _ => D.conjI (find_fact prems (is_list4 l)) (is_expression facts F x))
           | _ => D.conjI (find_fact facts (is_list4 l)) (is_expression facts F x) end))

    (* the facts about what is provable, too *)
    fun learn_provable facts = List.foldl (fn (th, fs) => case D.concl th of
        Meta ("Qx", ts) => let val h = mps (at ts provable_is_formula) [th] in D.conjE1 h :: D.conjE2 h :: fs end | _ => fs) facts facts
    fun translations_of facts ps f =
      let fun go [] ys facts = f (List.rev ys, facts) | go (p :: ps) ys facts = translation_of facts p (fn (y, facts) => go ps (y :: ys) facts)
      in go ps [] facts end
    val stage04_to_stage03 = lemma (induct Qx []
      (fn [l, x] => alls ["m'", "y'"] (imps [list_translates (Var l) m', tx F n1 (Var x) (Var y')] (sl m' (Var y'))) | _ => raise Empty)
      (fn name => fn facts => fn hyps =>
        let
          val [l, x] = #args (find_rule Qx name)
          val hs = [list_translates l m', tx F n1 x (Var y')]
          val [hl, hy] = List.map D.assume hs
          val facts = learn hy (learn_list hl (grow (learn_provable facts)))
          fun use h m y ths = mps (at [code m, code y] h) ths
          (* from the proof of one translation of x: that of y' *)
          fun finish facts prove_it = let val (y, h) = translate facts x in carry (sl m') h hy (prove_it (facts, y)) end
          fun theorem facts (y, th) = #2 (from_nil facts m' (y, th))
          fun axiom ps = translations_of facts ps (fn (ys, facts) => finish facts (fn (facts, y) =>
            let val {by_clause, fm, ...} = logic facts m' in by_clause name (List.map code ys) (List.map fm ys) end))
        in generalise ["m'", "y'"] hs (case (name, hyps) of
             ("stage03", _) => take 1 (List.nth (split_conj 3 (mps (at [code p1] old_formulas) [find_fact facts (old p1)]), 2)) (fn ([y], h) =>
               let val facts = learn (D.conjE1 h) facts
                   val facts = List.nth (split_conj 3 (mps (at [code p1] old_formulas) [find_fact facts (old p1)]), 1) :: facts
                   val th = #2 (run_nil facts (Ap (Step (To (p1, y), D.conjE2 (D.conjE2 h)), Step (p1, find_fact facts (sl Nil p1)))))
               in carry (sl m') (D.conjE1 h) hy (theorem facts (y, th)) end | _ => raise Empty)
           | ("weakening", _) => axiom [p1, q1]
           | ("frege", _) => axiom [p1, q1, P "r1"]
           | ("double_negation", _) => axiom [p1]
           | ("instantiation", _) =>
               let val parts = split_conj 4 (mps (at [a1, i1, code F, code p1, code q1] put_is_expression) [find_fact facts (put a1 i1 F p1 q1)])
               in translations_of (grow (parts @ facts)) [p1, q1] (fn ([p, q], facts) => finish facts (fn (facts, y) => theorem facts (y,
                    mps (at [a1, i1, code p1, code q1, code p, code q] instantiation) (List.map (find_fact facts) [put a1 i1 F p1 q1, tx F n1 p1 p, tx F n1 q1 q])))
                  | _ => raise Empty) end
           | ("quantified_implication", _) =>
               translations_of (mps (at [i1, code F, code p1] absent_is_expression) [find_fact facts (absent i1 F p1)] :: facts) [p1, q1]
                 (fn ([p, q], facts) => finish facts (fn (facts, _) =>
                   let val {by_clause, fm, ...} = logic facts m'
                       val not_in = mps (at [i1, code F, n1, code p1, code p] absent_in_translation) [find_fact facts (absent i1 F p1), name_1 (), find_fact facts (tx F n1 p1 p)]
                   in by_clause name [i1, code p, code q] [in_w facts i1, fm p, fm q, not_in] end) | _ => raise Empty)
           | ("class_term", _) => translations_of facts [p1] (fn ([p], facts) =>
               take 1 (mps (at [i1, k1, code p1, code p] class_term) (List.map (find_fact facts) [mem i1 u, mem k1 u, differ k1 i1, tx F n1 p1 p]))
                 (fn ([y], h) => carry (sl m') (D.conjE1 h) hy (theorem (learn (D.conjE1 h) facts) (y, D.conjE2 h)) | _ => raise Empty) | _ => raise Empty)
           | ("assumption", _) => #by_clause (logic facts m') "assumption" [y'] [form Fm facts (Var y'),
               mps (at [code m', y'] (mps (at [code p1, code l1] occurs_translated) [find_fact facts (occurs4 p1 l1)])) [hl, hy]]
           | ("mp", [h1, h2]) => translations_of facts [p1] (fn ([p], facts) =>
               let val {by_clause, fm, ...} = logic facts m' val (f, hf) = translate facts (To (p1, q1)) in
                 case f of To (_, y) => carry (sl m') (find_fact facts (tx F n1 q1 y)) hy
                   (by_clause "mp" [code p, code y] [fm p, fm y, use h1 m' p [hl, find_fact facts (tx F n1 p1 p)], use h2 m' f [hl, hf]]) | _ => raise Empty end | _ => raise Empty)
           | ("gen", [h]) => translations_of facts [p1] (fn ([p], facts) => finish facts (fn (facts, _) =>
               let val {by_clause, fm, ...} = logic facts m'
                   val none = D.allI "x'" (discharge (occurs_in x' m') (fn ho =>
                     take 1 (mps (at [code x'] (mps (at [code l1, code m'] translated_occurs) [hl])) [ho]) (fn ([z], h) =>
                       mps (at [i1, code F, n1, code z, code x'] absent_in_translation)
                         [mps (at [code z] (find_fact facts (absent_in_list i1 l1))) [D.conjE1 h], name_1 (), D.conjE2 h] | _ => raise Empty)))
               in by_clause "gen" [i1, code p] [in_w facts i1, fm p, none, use h m' p [hl, find_fact facts (tx F n1 p1 p)]] end) | _ => raise Empty)
           | ("discharge", [h]) => translations_of facts [p1, q1] (fn ([p, q], facts) => finish facts (fn (facts, _) =>
               let val {by_clause, fm, ...} = logic facts m'
                   val longer = by facts Tl "cons" [] [p1, p, l1, m'] []
               in by_clause "discharge" [code p, code q] [fm p, fm q, use h (Cons (p, m')) q [longer, find_fact facts (tx F n1 q1 q)]] end) | _ => raise Empty)
           | (_, [h]) => take 1 (mps (at [code l1] list_translation_exists) [find_fact facts (is_list4 l1)]) (fn ([m], ht) =>
               let val facts = learn_list ht facts
                   val contained = D.allI "x'" (discharge (occurs_in x' m) (fn ho =>
                     take 1 (mps (at [code x'] (mps (at [code l1, code m] translated_occurs) [ht])) [ho]) (fn ([z], h) =>
                       mps (at [code m', code x'] (mps (at [code z, code m1] occurs_translated)
                         [mps (at [code z] (find_fact facts (contained4 l1 m1))) [D.conjE1 h]])) [hl, D.conjE2 h] | _ => raise Empty)))
               in mps (use_rule Sl "more" [] [code m, code m', y']) [form Ls facts m, form Ls facts m', form Fm facts (Var y'), contained, use h m (Var y') [ht, hy]] end
               | _ => raise Empty)
           | _ => raise Empty) end))

    (* ---- nothing new about sets and classes: a provable formula without class terms is a theorem of Stage03 ---- *)
    val nothing_new = prove ["x"] [Meta ("Qx", [code Nil, code x]), old x] (fn [h, ho] =>
      let val [_, fm, h2] = split_conj 3 (mps (at [code x] old_formulas) [ho])
      in take 1 h2 (fn ([y], h2) =>
           let val (ht, e) = (D.conjE1 h2, D.conjE2 h2)
               val facts = fm :: learn ht []
               val th = mps (at [code Nil, code y] (mps (at [code Nil, code x] stage04_to_stage03) [h])) [by [] Tl "nil" [] [] [], ht]
           in #2 (run_nil facts (Ap (Step (To (y, x), D.conjE1 e), Step (y, th)))) end | _ => raise Empty) end | _ => raise Empty)
  end
end;
