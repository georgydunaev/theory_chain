(* theory_chain/Stage00/workshop/translation.ML: every proof with the defined connectives gives a proof
   without them. Load after logic.ML. Untrusted: BASE checks each theorem. *)
structure Translation =
struct
  local
    open BaseLanguage BasePairs BaseInference Inductive Logic
    structure D = BaseTrees
    val (x, y) = (v "x", v "y")
  in
    fun find_fact facts p =
      case List.find (fn th => D.concl th = p) facts of SOME th => th | NONE => raise BASE "find_fact"
    fun has facts p = List.exists (fn th => D.concl th = p) facts
    fun discharge p f = D.impI p (f (D.assume p))
    fun tr a b = Meta ("Tr", [a, b])
    fun pm a = Meta ("Pm", [a])

    (* ---- builders: a relation for a compound code, from facts about its names ---- *)
    fun form (r : relation) facts u =
      let
        val goal = holds r [] [code u]
        fun two name p q = mps (use_rule r name [] [code p, code q]) [form r facts p, form r facts q]
      in
        if has facts goal then find_fact facts goal else
        case u of
          Var _ => raise BASE ("form: nothing known, " ^ #meta r)
        | Falsum => use_rule r "falsum" [] []
        | Atom i => mps (use_rule r "atom" [] [i]) [find_fact facts (mem i w)]
        | To (p, q) => two "to" p q
        | Truth => use_rule r "truth" [] []
        | Neg p => mps (use_rule r "neg" [] [code p]) [form r facts p]
        | Con (p, q) => two "con" p q
        | Dis (p, q) => two "dis" p q
      end
    val fform = form Fm
    val gform = form Gm
    (* the translation of u, with (letter name, its translation) for the names in u *)
    fun star pairs u =
      let val go = star pairs in
        case u of
          Var a => (case List.find (fn (b, _) => a = b) pairs of SOME (_, c) => c | NONE => raise BASE "star")
        | Falsum => Falsum | Atom i => Atom i | To (p, q) => To (go p, go q)
        | Truth => Not Falsum | Neg p => Not (go p) | Con (p, q) => And (go p, go q) | Dis (p, q) => Or (go p, go q)
      end
    fun translate pairs facts u =
      let
        val goal = tr (code u) (code (star pairs u))
        fun parts ps = List.map code ps @ List.map (code o star pairs) ps
        fun by name ps =
          mps (use_rule Tr name [] (parts ps)) (List.map (fform facts) ps @ List.map (gform facts o star pairs) ps @ List.map (translate pairs facts) ps)
      in
        if has facts goal then find_fact facts goal else
        case u of
          Var _ => raise BASE "translate"
        | Falsum => use_rule Tr "falsum" [] []
        | Truth => use_rule Tr "truth" [] []
        | Atom i => mps (use_rule Tr "atom" [] [i]) [find_fact facts (mem i w)]
        | To (p, q) => by "to" [p, q] | Neg p => by "neg" [p] | Con (p, q) => by "con" [p, q] | Dis (p, q) => by "dis" [p, q]
      end
    fun names_of u = case u of
        Var a => [a] | Neg p => names_of p | To (p, q) => names_of p @ names_of q
      | Con (p, q) => names_of p @ names_of q | Dis (p, q) => names_of p @ names_of q | _ => []

    (* ---- the translation of a formula is a formula with _|_ and -> only ---- *)
    val translation_is_formula = lemma (
      induct Tr [] (fn [a, b] => conj (Meta ("Fm", [a])) (Meta ("Gm", [b])) | _ => raise Empty) (fn name => fn facts => fn _ =>
        let val [u, u2] = #args (find_rule Tr name) in D.conjI (fform facts u) (gform facts u2) end))
    fun learn th facts = case D.concl th of
        Meta ("Tr", [a, b]) => let val both = mps (at [a, b] translation_is_formula) [th] in th :: D.conjE1 both :: D.conjE2 both :: facts end
      | _ => th :: facts

    (* ---- every formula has a translation ---- *)
    val translation_exists = lemma (
      induct Fm [] (fn [a] => ex "y'" (tr a (v "y'")) | _ => raise Empty) (fn name => fn facts => fn hyps =>
        let
          val [u] = #args (find_rule Fm name)
          fun go (a :: rest) (h :: hyps) facts pairs = obtain h (fn (b, tb) => go rest hyps (learn tb facts) ((a, Var b) :: pairs))
            | go _ _ facts pairs = D.exI "y'" (tr (code u) (v "y'")) (code (star pairs u)) (translate pairs facts u)
        in go (names_of u) hyps facts [] end))

    (* ---- a formula has only one translation ---- *)
    val translation_unique = lemma (
      induct Tr [] (fn [a, b] => all "y'" (Imp (tr a (v "y'"), eq b (v "y'"))) | _ => raise Empty) (fn name => fn facts => fn hyps =>
        let
          val [u, u2] = #args (find_rule Tr name)
          val y2 = v "y'"
          val goal = eq (code u2) y2
          val firsts = names_of u
        in D.allI "y'" (discharge (tr (code u) y2) (fn h =>
          cases Tr [] [u, Var y2] facts h goal (fn _ => fn prems => fn left =>
            let
              (* for each part a of u: its translation in u2 is equal to the one found in the case *)
              fun other a = case List.find (fn th => case D.concl th of Meta ("Tr", [b, _]) => a = b | _ => false) prems of
                  SOME th => (case D.concl th of Meta (_, [_, c]) => (c, th) | _ => raise BASE "unique") | NONE => raise BASE "unique"
              val eqs = ListPair.map (fn (a, h) => let val (c, th) = other a in mps (at [c] h) [th] end) (firsts, hyps)
              val pairs = List.map (fn a => (a, Var (#1 (other a)))) firsts
              val result = star pairs u
              val same = with_equations eqs (eq (code u2) (code result)) (fn goal => case goal of Eq (a, _) => D.refl a | _ => raise BASE "unique")
            in case left of
                 [(_, _, e)] => D.subst "m!" (eq (code u2) (v "m!")) (sym e) same       (* e: y' = result *)
               | _ => raise BASE "translation_unique: the result" end))) end))
    fun unique t1 t2 = case (D.concl t1, D.concl t2) of
        (Meta (_, [a, b]), Meta (_, [_, c])) => mps (at [c] (mps (at [a, b] translation_unique) [t1])) [t2]
      | _ => raise BASE "unique"

    (* ---- the main induction, over the proofs with the defined connectives ---- *)
    fun ax_k facts p q = mps (use_rule Pm "weakening" [] [code p, code q]) [gform facts p, gform facts q]
    fun ax_s facts p q r = mps (use_rule Pm "frege" [] [code p, code q, code r]) [gform facts p, gform facts q, gform facts r]
    fun p_mp facts p q thp thpq = mps (use_rule Pm "mp" [] [code p, code q]) [gform facts p, gform facts q, thp, thpq]
    val identity = lemma (      (* (p -> p) is provable *)
      let val p = P "p" val h = Meta ("Gm", [v "p"]) val facts = [D.assume h]
          val pp = To (p, p)
          val step = p_mp facts (To (p, To (pp, p))) (To (To (p, pp), pp)) (ax_k facts p pp) (ax_s facts p pp p)
      in generalise ["p"] [h] (p_mp facts (To (p, pp)) pp (ax_k facts p p) step) end)
    fun phi a = ex "y'" (conj (tr a (v "y'")) (pm (v "y'")))
    val every_proof_translates = lemma (
      induct Pe [] (fn [a] => phi a | _ => raise Empty) (fn name => fn facts => fn hyps =>
        let
          val [u] = #args (find_rule Pe name)
          fun give u u2 whole th = D.exI "y'" (conj (tr (code u) (v "y'")) (pm (v "y'"))) (code u2) (D.conjI whole th)
          fun with_translations [] facts pairs k = k facts pairs
            | with_translations (a :: rest) facts pairs k =
                if List.exists (fn (b, _) => a = b) pairs then with_translations rest facts pairs k else
                obtain (mps (at [a] translation_exists) [find_fact facts (Meta ("Fm", [a]))]) (fn (b, tb) =>
                  with_translations rest (learn tb facts) ((a, Var b) :: pairs) k)
        in
          case (name, hyps) of
            ("mp", [h1, h2]) => obtain h1 (fn (a, both1) => obtain h2 (fn (c, both2) =>
              cases Tr [] [To (P "p1", P "q1"), Var c] facts (D.conjE1 both2) (phi (code u)) (fn _ => fn prems => fn left =>
                case left of
                  [(_, To (Var a2, Var b), e)] =>     (* c is a2 -> b, and a2 is a *)
                    let
                      val (t1, t2) = (find_fact prems (tr (v "p1") a2), find_fact prems (tr (v "q1") b))
                      val facts = learn t1 (learn t2 facts)
                      val thc = rewrite "m!" (pm (v "m!")) e (D.conjE2 both2)
                      val tha = rewrite "m!" (pm (v "m!")) (sym (unique t1 (D.conjE1 both1))) (D.conjE2 both1)
                    in give (P "q1") (Var b) t2 (p_mp facts (Var a2) (Var b) tha thc) end
                | _ => raise BASE "mp")))
          | _ => with_translations (names_of u) facts [] (fn facts => fn pairs =>
              let val u2 = star pairs u
                  fun parts xs = List.map (code o star pairs o P) xs
                  val vars = #vars (find_rule Pe name)
              in give u u2 (translate pairs facts u)
                   (if List.exists (fn c : rule => #name c = name) (#rules Pm)
                    then mps (use_rule Pm name [] (parts vars)) (List.map (gform facts o star pairs o P) vars)
                    else case u2 of      (* a defining axiom becomes (q -> q) *)
                      To (q, _) => mps (at [code q] identity) [gform facts q] | _ => raise BASE "definition") end)
        end))

    (* the claim: x is provable with the defined connectives --> its translation y is provable without them *)
    val translated_theorem = lemma (
      let
        val (hx, hy) = (Meta ("Pe", [x]), tr x y)
        val th = obtain (mps (at [x] every_proof_translates) [D.assume hx]) (fn (b, both) =>
                   rewrite "m!" (pm (v "m!")) (unique (D.conjE1 both) (D.assume hy)) (D.conjE2 both))
      in generalise ["x", "y"] [hx, hy] th end)

    (* a formula without the defined connectives is its own translation *)
    val basic_is_unchanged = lemma (
      induct Gm [] (fn [a] => conj (Meta ("Fm", [a])) (tr a a) | _ => raise Empty) (fn name => fn facts => fn hyps =>
        let val [u] = #args (find_rule Gm name)
            val facts = List.concat (List.map (fn h => [D.conjE1 h, D.conjE2 h]) hyps) @ facts
            val pairs = List.map (fn a => (a, Var a)) (names_of u)
        in D.conjI (fform facts u) (translate pairs facts u) end))
    (* so the defined connectives prove nothing new about the old formulas *)
    val nothing_new = lemma (
      let val (hx, hg) = (Meta ("Pe", [x]), Meta ("Gm", [x]))
      in generalise ["x"] [hx, hg]
           (mps (at [x, x] translated_theorem) [D.assume hx, D.conjE2 (mps (at [x] basic_is_unchanged) [D.assume hg])]) end)
  end
end;
