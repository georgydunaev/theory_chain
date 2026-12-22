(* theory_chain/Stage00/workshop/main_theorem.ML: if the theory with "=" proves p, then the theory
   without "=" proves the translation of p. Load after translation.ML. Untrusted. *)
structure MainTheorem =
struct
  local
    open BaseLanguage BasePairs BaseInference Inductive Logic Translation
    structure D = BaseTrees
  in
    (* ---- proofs in the language without "=": facts are what is known about the names ---- *)
    fun pm u = Meta ("Pm", [code u])
    fun ax_k facts p q = mps (use_rule Pm "weakening" [] [code p, code q]) [gform facts p, gform facts q]
    fun ax_s facts p q r = mps (use_rule Pm "frege" [] [code p, code q, code r]) [gform facts p, gform facts q, gform facts r]
    fun p_mp facts p q thp thpq = mps (use_rule Pm "mp" [] [code p, code q]) [gform facts p, gform facts q, thp, thpq]
    (* |- h -> (p -> q),  |- h -> p  give  |- h -> q *)
    fun under facts h p q thpq thp =
      p_mp facts (To (h, p)) (To (h, q)) thp (p_mp facts (To (h, To (p, q))) (To (To (h, p), To (h, q))) thpq (ax_s facts h p q))
    fun lift facts h p thp = p_mp facts p (To (h, p)) thp (ax_k facts p h)
    fun identity facts h = under facts h (To (h, h)) h (ax_k facts h (To (h, h))) (ax_k facts h h)

    val both_provable =     (* p and q provable give (p and q) provable *) lemma (
      let
        val (p, q) = (P "p", P "q")
        val hs = [Meta ("Gm", [v "p"]), Meta ("Gm", [v "q"]), pm p, pm q]
        val facts = List.map D.assume hs
        val [_, _, thp, thq] = facts
        val h = To (p, Not q)
        val th = under facts h p (Not q) (identity facts h) (lift facts h p thp)
        val th = under facts h q Falsum th (lift facts h q thq)
      in generalise ["p", "q"] hs th end)

    (* (all k ((k in a) <-> (k in b))) -> (all l ((l in a) <-> (l in b))) *)
    fun rename_bound facts (k, l, a, b) =
      let
        fun body k = Iff (Member (k, a), Member (k, b))
        val e = same_elements (k, a, b)
        val inst = mps (use_rule Pm "instantiation" [] [k, l, code (body k), code (body l)])
                     [in_w2 facts k, in_w2 facts l, gform facts (body k), gform facts (body l), substitute facts (l, k) (body k) (body l)]
        val step = To (e, body l)
        val gen = mps (use_rule Pm "gen" [] [l, code step]) [in_w2 facts l, gform facts step, inst]
        val move = mps (use_rule Pm "quantified_implication" [] [l, code e, code (body l)])
                     [in_w2 facts l, gform facts e, gform facts (body l), not_free facts l e]
      in p_mp facts (Forall (l, step)) (To (e, Forall (l, body l))) gen move end
    val definition_translated = lemma (
      let
        val (a, b, k) = (v "a1", v "b1", v "k1")
        val hs = [mem a w, mem b w, mem k w, differ k a, differ k b]
        val facts = List.map D.assume hs
        val (e, f) = (same_elements (z, a, b), same_elements (k, a, b))
        val th = mps (at [code (To (e, f)), code (To (f, e))] both_provable)
                   [gform facts (To (e, f)), gform facts (To (f, e)), rename_bound facts (z, k, a, b), rename_bound facts (k, z, a, b)]
      in generalise ["a1", "b1", "k1"] hs th end)

    (* ---- the main induction, over the proofs with "=" ---- *)
    fun phi a = ex "y'" (conj (tr a (v "y'")) (Meta ("Pm", [v "y'"])))
    val every_proof_translates = lemma (
      induct Pe [] (fn [a] => phi a | _ => raise Empty) (fn name => fn facts => fn hyps =>
        let
          val [u] = #args (find_rule Pe name)
          val goal = phi (code u)
          fun give facts u2 th = D.exI "y'" (conj (tr (code u) (v "y'")) (Meta ("Pm", [v "y'"]))) (code u2) (D.conjI (translate facts u u2) th)
          (* translations of the names xs *)
          fun with_translations [] facts k = k facts []
            | with_translations (x :: xs) facts k =
                obtain (mps (at [v x] translation_exists) [find_fact facts (Meta ("Fm", [v x]))]) (fn (a, ta) =>
                  with_translations xs (range facts ta) (fn facts => fn rest => k facts (Var a :: rest)))
        in
          case (name, hyps) of
            ("axiom", _) => with_translations ["p1"] facts (fn facts => fn [p] =>
              let val inside = mps (at [v "p1", code p] (D.assume axioms_translated)) [translate facts (P "p1") p, find_fact facts (mem (v "p1") (v "t"))]
              in give facts p (mps (use_rule Pm "axiom" [] [code p]) [gform facts p, inside]) end | _ => raise Empty)
          | ("weakening", _) => with_translations ["p1", "q1"] facts (fn facts => fn [p, q] =>
              give facts (To (p, To (q, p))) (ax_k facts p q) | _ => raise Empty)
          | ("frege", _) => with_translations ["p1", "q1", "r1"] facts (fn facts => fn [p, q, r] =>
              give facts (To (To (p, To (q, r)), To (To (p, q), To (p, r)))) (ax_s facts p q r) | _ => raise Empty)
          | ("double_negation", _) => with_translations ["p1"] facts (fn facts => fn [p] =>
              give facts (To (Not (Not p), p)) (mps (use_rule Pm "double_negation" [] [code p]) [gform facts p]) | _ => raise Empty)
          | ("instantiation", _) => with_translations ["p1"] facts (fn facts => fn [p] =>
              let val (i, j) = (v "i1", v "j1")
                  val th = mps (at [j, i] translation_substitution) [find_fact facts (mem j w), find_fact facts (mem i w)]
                  val th = mps (at [v "p1", v "q1"] th) [find_fact facts (Meta ("Sf", [j, i, v "p1", v "q1"]))]
              in obtain (mps (at [code p] th) [translate facts (P "p1") p]) (fn (q, both) =>
                   let val facts = D.conjE2 both :: range facts (D.conjE1 both)
                   in give facts (To (Forall (i, p), Var q))
                        (mps (use_rule Pm "instantiation" [] [i, j, code p, q])
                           [in_w2 facts i, in_w2 facts j, gform facts p, gform facts (Var q), substitute facts (j, i) p (Var q)]) end)
              end | _ => raise Empty)
          | ("quantified_implication", _) => with_translations ["p1", "q1"] facts (fn facts => fn [p, q] =>
              let val i = v "i1"
                  val nf = mps (at [i] translation_not_free) [find_fact facts (mem i w)]
                  val nf = mps (at [code p] (mps (at [v "p1"] nf) [find_fact facts (Meta ("Nf", [i, v "p1"]))])) [translate facts (P "p1") p]
              in give facts (To (Forall (i, To (p, q)), To (p, Forall (i, q))))
                   (mps (use_rule Pm "quantified_implication" [] [i, code p, code q]) [in_w2 facts i, gform facts p, gform facts q, nf]) end | _ => raise Empty)
          | ("mp", [h1, h2]) => obtain h1 (fn (a, both1) => obtain h2 (fn (c, both2) =>
              cases Tr [] [To (P "p1", P "r1"), Var c] facts (D.conjE1 both2) goal (fn _ => fn prems => fn left =>
                case left of
                  [(_, To (Var a2, Var b), e)] =>     (* c is a2 -> b, and a2 is a *)
                    let
                      val facts = learn (prems @ facts) (D.conjE1 both1 :: List.filter (fn th => case D.concl th of Meta ("Tr", _) => true | _ => false) prems)
                      val same = unique (find_fact prems (tr (v "p1") a2)) (D.conjE1 both1)
                      val thc = rewrite "m!" (Meta ("Pm", [v "m!"])) e (D.conjE2 both2)
                      val tha = rewrite "m!" (Meta ("Pm", [v "m!"])) (sym same) (D.conjE2 both1)
                    in give facts (Var b) (p_mp facts (Var a2) (Var b) tha thc) end
                | _ => raise BASE "mp")))
          | ("gen", [h]) => obtain h (fn (a, both) =>
              let val facts = range facts (D.conjE1 both)
              in give facts (Forall (v "i1", Var a)) (mps (use_rule Pm "gen" [] [v "i1", a]) [in_w2 facts (v "i1"), gform facts (Var a), D.conjE2 both]) end)
          | ("definition_of_equality", _) =>
              let val (a, b, k) = (v "a1", v "b1", v "k1")
              in give facts (Iff (same_elements (z, a, b), same_elements (k, a, b))) (mps (at [a, b, k] definition_translated) facts) end
          | _ => raise BASE "every_proof_translates"
        end))

    (* the claim: provable x --> (y is the translation of x --> provable without "=" y) *)
    val translated_theorem = lemma (
      let
        val (x, y) = (v "x", v "y")
        val (hx, hy) = (Meta ("Pe", [x]), Meta ("Tr", [x, y]))
        val th = obtain (mps (at [x] every_proof_translates) [D.assume hx]) (fn (b, both) =>
                   rewrite "m!" (Meta ("Pm", [v "m!"])) (unique (D.conjE1 both) (D.assume hy)) (D.conjE2 both))
      in generalise ["x", "y"] [hx, hy] th end)

    val _ = print ("\n@@main theorem; hypotheses: " ^ Int.toString (List.length (D.hyps translated_theorem)) ^
                   ", of these induction: " ^ Int.toString (List.length (!requests)) ^ "\n")
  end
end;
