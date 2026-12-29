(* theory_chain/Stage00/workshop/class_terms/rules.ML: derived rules of the coded Stage03, for proof.ML. Load after
   logic.ML. Untrusted: BASE checks each theorem. *)
structure Rules =
struct
  local
    open BaseLanguage BasePairs BaseInference Inductive Logic Hilbert
    structure D = BaseTrees
    val (l, p, q, r, x, y) = (P "l", P "p", P "q", P "r", P "x", P "y")
    val (i, j, k, m, n, c, z) = (v "i", v "j", v "k", v "m", v "n", v "c", v "z")
  in
    structure Equality = Proof
    structure Replacement = Equality.Replacement
    structure Deduction = Replacement.Deduction
    fun turned th = (* a <> b. Gives b <> a *)
      case D.concl th of Imp (Eq (a, b), Bot) => discharge (eq b a) (fn h => D.impE th (sym h)) | _ => raise BASE "turned"
    fun sq l x = Meta ("Sq", [code l, code x])
    fun sl l x = Meta ("Sl", [code l, code x])
    fun eqv l x y = conj (sl l (To (x, y))) (sl l (To (y, x)))
    fun is_formula x = Meta ("Fm", [code x])
    fun is_list l = Meta ("Ls", [code l])
    fun prove vars hs f = lemma (generalise vars hs (f (List.map D.assume hs)))
    fun logic facts l = logic_in [(l, form Ls facts l)] Sl Fm facts

    (* ---- the fixed names ---- *)
    val base =
      split_conj (4 + 4 + 12) (D.assume reserved)
    (* a variable of Stage04 is one of Stage03 *)
    fun in_w facts a =
      if has facts (mem a w) then find_fact facts (mem a w)
      else mps (at [a] (D.assume variables_of_stage03)) [find_fact facts (mem a u)]
    fun apart facts a b =
      let
        fun known p = has facts p
        fun by_u a b = discharge (eq a b) (fn e =>                             (* a is in u, b is not *)
          D.impE (find_fact facts (neg (mem b u))) (rewrite "m!" (mem (v "m!") u) e (find_fact facts (mem a u))))
      in if known (differ a b) then find_fact facts (differ a b)
         else if known (differ b a) then turned (find_fact facts (differ b a))
         else if known (mem a u) andalso known (neg (mem b u)) then by_u a b
         else if known (mem b u) andalso known (neg (mem a u)) then turned (by_u b a)
         else raise BASE "apart" end
    (* the facts, those about the fixed names, and what follows for the variables *)
    fun grow facts =
      let
        val facts = facts @ base
        val facts = List.concat (List.map (fn th => 
          case D.concl th of
            Imp (Imp (In (a, s), _), Bot) =>
              if D.concl th = new_name a then split_conj 3 th else [th]
          | _ => [th]) facts)
      in facts @ List.mapPartial (fn th => case D.concl th of
           In (a, s) => if s = u andalso not (has facts (mem a w)) then SOME (in_w facts a) else NONE | _ => NONE) facts end

    (* the clause for the given values; its premises are found among ths and facts, or they say that a value is a set *)
    fun by facts (r : relation) name ps vals ths =
      let
        val all = ths @ facts
        fun go 0 th = th
          | go n th =
              (case D.concl th of
                 Imp (p, _) =>
                   let
                     fun of_set [] = (case p of In (a, _) => in_w all a | _ => (print ("\n@@missing premise of " ^ name ^ "\n"); raise BASE "by"))
                       | of_set (u :: us) = if p = set (code u) then code_is_a_set all u else of_set us
                   in go (n - 1) (D.impE th (if has all p then find_fact all p else of_set vals)) end
               | _ => raise BASE "by")
      in go (List.length (#prems (find_rule r name))) (use_rule r name ps (List.map code vals)) end

    (* the expression u is of that kind; for its names, it is among the facts *)
    fun is_expression facts kind u =
      if has facts (is_a kind u) then find_fact facts (is_a kind u) else
      let val (f, t) = (is_expression facts Falsum, is_expression facts Nil)
          fun use name vals ths = by facts Ex name [] vals ths
      in case u of
          Falsum => use "falsum" [] []
        | To (p, q) => use "to" [p, q] [f p, f q]
        | Forall (i, p) => use "forall" [Var i, p] [f p]
        | Member (a, b) => use "member" [Var a, Var b] [t (Var a), t (Var b)]
        | Within (a, b) => use "member" [a, b] [t a, t b]
        | Abstract (i, p) => use "class" [Var i, p] [f p]
        | _ => use "variable" [u] [] end

    (* ---- the conditions of the axioms, for a formula that is written out. For its names, they are among the facts ---- *)
    fun nf facts n x =
      let val (fm, inw) = (form Fm facts, in_w facts) in
        if has facts (not_free n x) then find_fact facts (not_free n x) else
        case x of
          Falsum => mps (use_rule Nf "falsum" [n] []) [inw n]
        | Member (a, b) => mps (use_rule Nf "member" [n] [a, b]) [inw n, inw a, inw b, apart facts a n, apart facts b n]
        | To (p, q) => mps (use_rule Nf "to" [n] [code p, code q]) [inw n, fm p, fm q, nf facts n p, nf facts n q]
        | Forall (k, p) =>
            if k = n then mps (use_rule Nf "bound" [n] [code p]) [inw n, fm p]
            else mps (use_rule Nf "forall" [n] [k, code p]) [inw n, inw k, fm p, nf facts n p]
        | _ => find_fact facts (not_free n x)
      end
    fun ff facts (j, i) x =
      let val (fm, inw) = (form Fm facts, in_w facts)
          fun by name vars ths = mps (use_rule Ff name [j, i] vars) (inw j :: inw i :: ths) in
        case x of
          Falsum => by "falsum" [] []
        | Member (a, b) => by "member" [a, b] [inw a, inw b]
        | To (p, q) => by "to" [code p, code q] [fm p, fm q, ff facts (j, i) p, ff facts (j, i) q]
        | Forall (k, p) =>
            if k = i then by "absent" [k, code p] [inw k, fm p, nf facts i x]
            else (case SOME (apart facts k j) handle BASE _ => NONE of
                SOME h => by "forall" [k, code p] [inw k, h, fm p, ff facts (j, i) p]
              | NONE => by "absent" [k, code p] [inw k, fm p, nf facts i x])
        | _ => find_fact facts (Meta ("Ff", [j, i, code x]))
      end
    (* "and" and "exists" are found in a formula that is written out, and each has a lemma about names: so the long proofs
       do not take these signs apart *)
    datatype parts = Both of code * code | Some of term * code | Other
    fun parts_of (To (To (p, To (q, Falsum)), Falsum)) = Both (p, q)
      | parts_of (To (Forall (i, To (p, Falsum)), Falsum)) = Some (i, p)
      | parts_of _ = Other
    (* x[j/i], and the proof. special: what is done before the rules for each sign *)
    fun substitute special facts (j, i) x =
      let val su = substitute special
          val (fm, inw) = (form Fm facts, in_w facts)
          fun by name vars ths = mps (use_rule Su name [j, i] vars) (inw j :: inw i :: ths)
          fun value a = if a = i then (j, ground [D.refl i, D.refl j] (becomes (j, i) i j))
                        else (a, ground [apart facts a i, D.refl a] (becomes (j, i) a a)) in
        case (special facts (j, i) x, x) of
          (SOME found, _) => found
        | (_, Falsum) => (x, by "falsum" [] [])
        | (_, Member (a, b)) =>
            let val ((a2, ha), (b2, hb)) = (value a, value b)
            in (Member (a2, b2), by "member" [a, b, a2, b2] [inw a, inw b, inw a2, inw b2, ha, hb]) end
        | (_, To (p, q)) =>
            let val ((p2, hp), (q2, hq)) = (su facts (j, i) p, su facts (j, i) q)
            in (To (p2, q2), by "to" (List.map code [p, q, p2, q2]) (List.map fm [p, q, p2, q2] @ [hp, hq])) end
        | (_, Forall (k, p)) =>
            if k = i then (x, by "bound" [code p] [fm p]) else
            let val (p2, hp) = su facts (j, i) p
            in (Forall (k, p2), by "forall" [k, code p, code p2] [inw k, apart facts k i, fm p, fm p2, hp]) end
        | _ =>
            (case List.find (fn th => case D.concl th of Meta ("Su", [j', i', s, _]) => j' = j andalso i' = i andalso s = code x | _ => false) facts of
               SOME th => (case D.concl th of Meta (_, [_, _, _, y]) => (Var y, th) | _ => raise BASE "su")
             | NONE => raise BASE "su: nothing known")
      end
    fun by_rules _ _ _ = NONE
    val (x2, y2) = (P "x2", P "y2")
    fun becomes_in (j, i) x y = Meta ("Su", [j, i, code x, code y])
    val substituted_and = prove ["j", "i", "x", "y", "x2", "y2"]
      ([mem j w, mem i w] @ List.map is_formula [x, y, x2, y2] @ [becomes_in (j, i) x x2, becomes_in (j, i) y y2])
      (fn facts => #2 (substitute by_rules facts (j, i) (And (x, y))))
    val substituted_some = prove ["j", "i", "k", "x", "x2"]
      ([mem j w, mem i w, mem k w, differ k i] @ List.map is_formula [x, x2] @ [becomes_in (j, i) x x2])
      (fn facts => #2 (substitute by_rules facts (j, i) (some k x)))
    fun by_lemmas facts (j, i) x =
      let val (fm, inw) = (form Fm facts, in_w facts) in
        case parts_of x of
          Both (p, q) =>
            let val ((p2, hp), (q2, hq)) = (su facts (j, i) p, su facts (j, i) q)
            in SOME (And (p2, q2), mps (at ([j, i] @ List.map code [p, q, p2, q2]) substituted_and) ([inw j, inw i] @ List.map fm [p, q, p2, q2] @ [hp, hq])) end
        | Some (k, p) =>
            if k = i then NONE else
            let val (p2, hp) = su facts (j, i) p
            in SOME (some k p2, mps (at ([j, i, k] @ List.map code [p, p2]) substituted_some) ([inw j, inw i, inw k, apart facts k i] @ List.map fm [p, p2] @ [hp])) end
        | Other => NONE
      end
    and su facts (j, i) x = substitute by_lemmas facts (j, i) x
    (* y is x with some i replaced by j *)
    fun le facts (i, j) (x, y) =
      let val (fm, inw) = (form Fm facts, in_w facts)
          fun by name vars ths = mps (use_rule Le name [i, j] vars) (inw i :: inw j :: ths) in
        if x = y then by "same" [code x] [fm x] else
        case (x, y) of
          (Member (a, b), Member (a2, b2)) =>
            if a = a2 then by "right" [a] [inw a] else if b = b2 then by "left" [b] [inw b] else by "both" [] []
        | (To (p, q), To (p2, q2)) =>
            by "to" (List.map code [p, q, p2, q2]) (List.map fm [p, q, p2, q2] @ [le facts (i, j) (p, p2), le facts (i, j) (q, q2)])
        | (Forall (k, p), Forall (_, p2)) =>
            by "forall" [k, code p, code p2] [inw k, apart facts k i, apart facts k j, fm p, fm p2, le facts (i, j) (p, p2)]
        | _ => raise BASE "le"
      end
    val nothing_in_nil = Equality.nothing_in_nil
    val x' = P "x'"
    fun none_in_nil n = D.allI "x'" (discharge (occurs_in x' Nil) (fn h => nothing_in_nil x' h (not_free n x')))
    val not_in_cons = prove ["n", "p", "l"] [is_formula p, is_list l, not_free n p, free_in_none n l] (fn facts =>
      D.allI "x'" (discharge (occurs_in x' (Cons (p, l))) (fn h =>
        cases Oc [] [x', Cons (p, l)] facts h (not_free n x') (fn name => fn prems => fn left =>
          if name = "later" then D.impE (at [v "x'"] (List.nth (facts, 3))) (find_fact prems (occurs_in x' l))
          else case left of
            (_, _, e) :: _ => rewrite "m!" (not_free n (P "m!")) (if #1 (sides e) = v "x'" then sym e else e) (List.nth (facts, 2))
          | [] => raise BASE "not_in_cons"))))
    (* n is not free in the list l, written out: Nil or Cons *)
    fun none_in facts n l =
      case l of
        Nil => none_in_nil n
      | Cons (p, l) => mps (at [n, code p, code l] not_in_cons) [form Fm facts p, form Ls facts l, nf facts n p, none_in facts n l]
      | _ => find_fact facts (free_in_none n l)

    (* ---- theorems of Stage01 are theorems of Stage03 ---- *)
    fun same_clause old new name facts hyps =
      let
        val {vars, prems, ...} = find_rule new name
        fun premises (Rec _ :: ps) (_ :: ths) (h :: hs) = h :: premises ps ths hs
          | premises (_ :: ps) (th :: ths) hs = th :: premises ps ths hs
          | premises _ _ _ = []
      in mps (use_rule old name [] (names vars)) (premises prems facts hyps) end
    val stage01_in_stage03 = lemma (induct Sq [] (fn ts => holds Sl [] ts) (fn name => fn facts => fn hyps => same_clause Sl Sq name facts hyps))
    fun lift l x th = mps (at [code l, code x] stage01_in_stage03) [th]
    val more_assumptions = prove ["l", "x"] [is_list l, is_formula x, sl Nil x] (fn facts =>
      let val contained = D.allI "x'" (discharge (occurs_in x' Nil) (fn h => nothing_in_nil x' h (occurs_in x' l)))
      in mps (use_rule Sl "more" [] [code Nil, code l, code x]) [form Ls facts Nil, hd facts, List.nth (facts, 1), contained, List.nth (facts, 2)] end)
    (* from a theorem without assumptions: the same from the assumptions in l *)
    fun from_nil facts l (x, th) = if l = Nil then (x, th) else (x, mps (at [code l, code x] more_assumptions) [form Ls facts l, form Fm facts x, th])
    fun assumed facts x =              (* from the one assumption x *)
      (x, mps (use_rule Sl "assumption" [] [code (Cons (x, Nil)), code x]) [form Ls facts (Cons (x, Nil)), form Fm facts x,
        mps (use_rule Oc "here" [] [code x, code Nil]) [form Fm facts x, form Ls facts Nil]])
    fun discharged facts l x (y, th) = (* from y, from the assumption x and those in l: (x -> y) *)
      (To (x, y), mps (use_rule Sl "discharge" [] [code l, code x, code y]) [form Ls facts l, form Fm facts x, form Fm facts y, th])
    fun generalised facts l n (x, th) =
      (Forall (n, x), mps (use_rule Sl "gen" [] [code l, n, code x]) [form Ls facts l, in_w facts n, form Fm facts x, none_in facts n l, th])

    (* ---- "and" ---- *)
    val and_laws = prove ["l", "x", "y"] [is_list l, is_formula x, is_formula y] (fn facts =>
      let
        val {k, lam, run, by_clause, fm, ...} = logic facts l
        fun dn p = Step (To (Not (Not p), p), by_clause "double_negation" [code p] [fm p])
        val f = To (x, Not y)
        val left = lam (1, Not f) (Ap (dn x, lam (2, Not x) (Ap (Assumed (1, Not f), lam (3, x) (Ap (Step (k Falsum y), Ap (Assumed (2, Not x), Assumed (3, x))))))))
        val right = lam (1, Not f) (Ap (dn y, lam (2, Not y) (Ap (Assumed (1, Not f), lam (3, x) (Assumed (2, Not y))))))
        val pair = lam (1, x) (lam (2, y) (lam (3, f) (Ap (Ap (Assumed (3, f), Assumed (1, x)), Assumed (2, y)))))
      in conjs_intro (List.map (#2 o run) [left, right, pair]) end)
    fun and_steps facts l (x, y) =
      case split_conj 3 (mps (at (List.map code [l, x, y]) and_laws) [form Ls facts l, form Fm facts x, form Fm facts y]) of
        [a, b, c] => (Step (To (And (x, y), x), a), Step (To (And (x, y), y), b), Step (To (x, To (y, And (x, y))), c)) | _ => raise Empty
    fun step (x, th) = Step (x, th)
    fun iff_of facts l (x, y) th =       (* from eqv l x y: both_ways (x, y) *)
      let val (_, _, pair) = and_steps facts l (To (x, y), To (y, x))
      in #run (logic facts l) (Ap (Ap (pair, Step (To (x, y), D.conjE1 th)), Step (To (y, x), D.conjE2 th))) end
    fun of_iff facts l (x, y) th =       (* and back; th: a proof *)
      let val (a, b, _) = and_steps facts l (To (x, y), To (y, x))
      in (Ap (a, th), Ap (b, th)) end

    (* ---- "exists" ---- *)
    val exists_intro = prove ["l", "i", "j", "p", "q"]
      [is_list l, mem i w, mem j w, is_formula p, is_formula q, Meta ("Ff", [j, i, code p]), Meta ("Su", [j, i, code p, code q])] (fn facts =>
      let
        val {lam, run, by_clause, fm, ...} = logic facts l
        val (_, s) = su facts (j, i) (Not p)
        val inst = Step (To (Forall (i, Not p), Not q), by_clause "instantiation" [i, j, code (Not p), code (Not q)]
          [in_w facts i, in_w facts j, fm (Not p), fm (Not q), ff facts (j, i) (Not p), s])
        val none = Forall (i, Not p)
      in #2 (run (lam (1, q) (lam (2, none) (Ap (Ap (inst, Assumed (2, none)), Assumed (1, q)))))) end)
    (* (p[j/i] -> (exists i p)) *)
    fun to_exists facts l (j, i) p =
      let val (q, s) = su facts (j, i) p
      in Step (To (q, some i p), mps (at [code l, i, j, code p, code q] exists_intro)
           [form Ls facts l, in_w facts i, in_w facts j, form Fm facts p, form Fm facts q, ff facts (j, i) p, s]) end
    val exists_elim = prove ["l", "i", "p", "r"]
      [is_list l, mem i w, is_formula p, is_formula r, free_in_none i l, not_free i r, sl l (To (p, r))] (fn facts =>
      let
        val {lam, run, mp, by_clause, given, fm, ...} = logic facts l
        val (f, th) = run (lam (1, Not r) (lam (2, p) (Ap (Assumed (1, Not r), Ap (given (To (p, r)), Assumed (2, p))))))
        val every = generalised facts l i (f, th)
        val move = (To (Forall (i, f), To (Not r, Forall (i, Not p))), by_clause "quantified_implication" [i, code (Not r), code (Not p)]
          [in_w facts i, fm (Not r), fm (Not p), nf facts i (Not r)])
        val back = Step (mp move every)
        val dn = Step (To (Not (Not r), r), by_clause "double_negation" [code r] [fm r])
        val e = some i p
      in #2 (run (lam (1, e) (Ap (dn, lam (2, Not r) (Ap (Assumed (1, e), Ap (back, Assumed (2, Not r)))))))) end)
    (* from (p -> r): ((exists i p) -> r) *)
    fun from_exists facts l i (f, th) =
      case f of
        To (p, r) => Step (To (some i p, r), mps (at [code l, i, code p, code r] exists_elim)
          [form Ls facts l, in_w facts i, form Fm facts p, form Fm facts r, none_in facts i l, nf facts i r, th])
      | _ => raise BASE "from_exists"

    (* ---- equivalent formulas: from what is known about their names, by -> and all ---- *)
    val steps = Replacement.steps_in Sl
    fun congruent_by special facts l (x, y) =
      let val congruent = congruent_by special in
      if has facts (eqv l x y) then find_fact facts (eqv l x y)
      else if x = y then let val th = #2 (#identity (logic facts l) x) in D.conjI th th end
      else case (special facts l (x, y), x, y) of
        (SOME th, _, _) => th
      | (_, To (p, q), To (p2, q2)) =>
          let val (hp, hq) = (congruent facts l (p, p2), congruent facts l (q, q2))
              val {compose, ...} = steps facts l
          in D.conjI (compose (p, p2, D.conjE2 hp) (q, q2, D.conjE1 hq)) (compose (p2, p, D.conjE1 hp) (q2, q, D.conjE2 hq)) end
      | (_, Forall (k, p), Forall (_, p2)) =>
          let val h = congruent facts l (p, p2)
              val {quantified, ...} = steps facts l
              val quantified = quantified (k, none_in facts k l)
          in D.conjI (quantified (p, p2, D.conjE1 h)) (quantified (p2, p, D.conjE2 h)) end
      | _ => raise BASE "congruent"
      end
    val congruent_and = prove ["l", "x", "y", "x2", "y2"] ([is_list l] @ List.map is_formula [x, y, x2, y2] @ [eqv l x x2, eqv l y y2])
      (fn facts => congruent_by by_rules facts l (And (x, y), And (x2, y2)))
    val congruent_some = prove ["l", "k", "x", "x2"] ([is_list l, mem k w, is_formula x, is_formula x2, free_in_none k l, eqv l x x2])
      (fn facts => congruent_by by_rules facts l (some k x, some k x2))
    fun congruent facts l pair = congruent_by congruent_by_lemmas facts l pair
    and congruent_by_lemmas facts l (x, y) =
      case (parts_of x, parts_of y) of
        (Both (p, q), Both (p2, q2)) =>
          SOME (mps (at (List.map code [l, p, q, p2, q2]) congruent_and)
            ([form Ls facts l] @ List.map (form Fm facts) [p, q, p2, q2] @ [congruent facts l (p, p2), congruent facts l (q, q2)]))
      | (Some (k, p), Some (_, p2)) =>
          SOME (mps (at [code l, k, code p, code p2] congruent_some)
            [form Ls facts l, in_w facts k, form Fm facts p, form Fm facts p2, none_in facts k l, congruent facts l (p, p2)])
      | _ => NONE
    fun follow facts l (x, y, z) one two =       (* eqv l x y, eqv l y z: eqv l x z *)
      let
        val {lam, run, ...} = logic facts l
        fun go (x, y, z) a b = #2 (run (lam (1, x) (Ap (Step (To (y, z), b), Ap (Step (To (x, y), a), Assumed (1, x))))))
      in D.conjI (go (x, y, z) (D.conjE1 one) (D.conjE1 two)) (go (z, y, x) (D.conjE2 two) (D.conjE2 one)) end
    fun turn th = D.conjI (D.conjE2 th) (D.conjE1 th)
    fun eqv_from_nil facts l (x, y) th =
      D.conjI (#2 (from_nil facts l (To (x, y), D.conjE1 th))) (#2 (from_nil facts l (To (y, x), D.conjE2 th)))

    (* ---- equality ---- *)
    (* (i = i) *)
    val reflexive = prove ["k", "i"] [mem k w, mem i w] (fn facts =>
      let val a = Member (k, i)
          val th = #2 (#identity (logic facts Nil) a)
      in #2 (generalised facts Nil k (iff_of facts Nil (a, a) (D.conjI th th))) end)
    (* another bound variable in (i = j) *)
    val other_bound = prove ["z", "k", "i", "j"] [mem z w, mem k w, mem i w, mem j w, differ z i, differ z j, differ k i, differ k j] (fn facts =>
      let
        val known = find_fact facts
        val e = same z (i, j)
        val facts = form Fm facts e :: facts
        val l = Cons (e, Nil)
        val given = List.map known [mem i w, mem j w, mem z w, differ z i, differ z j, mem k w]
        val both = mps (at [i, j, z, k] Equality.elements) given
        val (a, b) = (Member (k, i), Member (k, j))
        val both = D.conjI (lift l (To (a, b)) (D.conjE1 both)) (lift l (To (b, a)) (D.conjE2 both))
        val not_in = mps (at [i, j, z, k] Equality.not_in_equality) (given @ [known (differ k i), known (differ k j)])
        val (f, th) = generalised (not_in :: facts) l k (iff_of facts l (a, b) both)
      in #2 (discharged facts Nil e (f, th)) end)
    (* ((i = j) -> (p -> q)) and ((i = j) -> (q -> p)), if q is p with some i replaced by j *)
    fun exchange facts (i, j) (p, q) =
      let
        val e = same n0 (i, j)
        val both = mps (at [i, j, n0, code p, code q] Equality.equal_variables)
          [in_w facts i, in_w facts j, in_w facts n0, apart facts n0 i, apart facts n0 j, le facts (i, j) (p, q)]
        fun one (p, q) th = step (discharged facts Nil e (To (p, q), lift (Cons (e, Nil)) (To (p, q)) th))
      in (one (p, q) (D.conjE1 both), one (q, p) (D.conjE2 both)) end

    (* ((all i p) -> p) *)
    fun itself facts l i p =
      let val th = mps (at [code p] (mps (at [i] Replacement.replaced_by_itself) [in_w facts i])) [form Fm facts p]
      in Step (To (Forall (i, p), p), mps (use_rule Sl "instantiation" [] [code l, i, i, code p, code p])
           [form Ls facts l, in_w facts i, in_w facts i, form Fm facts p, form Fm facts p, D.conjE1 th, D.conjE2 th]) end
    (* "the class m is given by x": (all z ((z in m) iff x)) *)
    fun given_by z x m = Forall (z, both_ways (Member (z, m), x))
    (* If c is given by x, then m is c exactly if m is given by x, too *)
    val given_the_same = prove ["m", "c", "z", "x"]
      [is_formula x, mem z w, mem m w, mem c w, differ z m, differ z c, differ n0 m, differ n0 c] (fn facts =>
      let
        val facts = grow facts
        val (bm, bc, e) = (given_by z x m, given_by z x c, same n0 (m, c))
        val facts = List.map (form Fm facts) [bm, bc, e] @ facts
        val l = Cons (bc, Nil)
        val {lam, run, ...} = logic facts l
        val (_, back) = exchange facts (m, c) (bm, bc)
        fun known_step (Step s) = Step (from_nil facts l s) | known_step _ = raise Empty
        val there = run (lam (1, e) (Ap (Ap (known_step back, Assumed (1, e)), step (assumed facts bc))))
        (* from both: they have the same elements *)
        val l2 = Cons (bm, l)
        val here = #run (logic facts l2)
        fun inside b (* b is in the list *) occurs c =
          let
            val body = both_ways (Member (z, c), x)
            val th = mps (use_rule Sl "assumption" [] [code l2, code b]) [form Ls facts l2, form Fm facts b, occurs]
          in of_iff facts l2 (Member (z, c), x) (Ap (itself facts l2 z body, Step (b, th))) end
        val first = mps (use_rule Oc "here" [] [code bm, code l]) [form Fm facts bm, form Ls facts l]
        val second = mps (use_rule Oc "later" [] [code bc, code bm, code l]) [form Fm facts bc, form Fm facts bm, form Ls facts l,
          mps (use_rule Oc "here" [] [code bc, code Nil]) [form Fm facts bc, form Ls facts Nil]]
        val ((m1, m2), (c1, c2)) = (inside bm first m, inside bc second c)
        val (a, b) = (Member (z, m), Member (z, c))
        val lam2 = #lam (logic facts l2)
        val same_z = generalised facts l2 z (iff_of facts l2 (a, b)
          (D.conjI (#2 (here (lam2 (1, a) (Ap (c2, Ap (m1, Assumed (1, a))))))) (#2 (here (lam2 (1, b) (Ap (m2, Ap (c1, Assumed (1, b)))))))))
        val rename = mps (at [z, n0, m, c] other_bound) (List.map (in_w facts) [z, n0, m, c] @ [apart facts z m, apart facts z c, apart facts n0 m, apart facts n0 c])
        val th = here (Ap (Step (from_nil facts l2 (To (same z (m, c), e), rename)), step same_z))
        val back = discharged facts l bm th
      in D.conjI (#2 there) (#2 back) end)

    (* ---- "there is a class n = i, and p" is p[i/n] ---- *)
    val one_point = prove ["n", "i", "p", "q"]
      [is_formula p, is_formula q, mem n w, mem i w, differ n i, differ n0 n, differ n0 i, Meta ("Le", [n, i, code p, code q]),
       not_free n q, Meta ("Ff", [i, n, code p]), Meta ("Su", [i, n, code p, code q])] (fn facts =>
      let
        val given = facts
        val facts = grow facts
        val e = same n0 (n, i)
        val {lam, run, ...} = logic facts Nil
        val both = mps (at [n, i, n0, code p, code q] Equality.equal_variables)
          [in_w facts n, in_w facts i, in_w facts n0, apart facts n0 n, apart facts n0 i, List.nth (given, 7)]
        val to_q = step (discharged (form Fm facts e :: facts) Nil e (To (p, q), lift (Cons (e, Nil)) (To (p, q)) (D.conjE1 both)))
        val (left, right, _) = and_steps facts Nil (e, p)
        val h = Assumed (1, And (e, p))
        val there = run (from_exists facts Nil n (run (lam (1, And (e, p)) (Ap (Ap (to_q, Ap (left, h)), Ap (right, h))))))
        val here = same n0 (i, i)
        val (_, _, pair) = and_steps facts Nil (here, q)
        val back = run (lam (1, q) (Ap (to_exists facts Nil (i, n) (And (e, p)),
          Ap (Ap (pair, Step (here, mps (at [n0, i] reflexive) [in_w facts n0, in_w facts i])), Assumed (1, q)))))
      in D.conjI (#2 there) (#2 back) end)
    fun at_point facts (n, i) p =        (* eqv Nil (some n (And (n = i, p))) p[i/n], and p[i/n] *)
      let val (q, s) = su facts (i, n) p
      in (q, mps (at [n, i, code p, code q] one_point)
           [form Fm facts p, form Fm facts q, in_w facts n, in_w facts i, apart facts n i, apart facts n0 n, apart facts n0 i,
            le facts (n, i) (p, q), nf facts n q, ff facts (i, n) p, s]) end
  end
end;
