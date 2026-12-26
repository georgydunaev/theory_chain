(* theory_chain/Stage00/workshop/definitions.ML: each relation of a theorem becomes a class, given by two
   statements: it is closed under the clauses (closed), and every class that is closed under them
   contains it (least). Load after inductive.ML. Untrusted.

   The classes stay names in the theorems: nothing is unfolded, so the statements stay short and contain
   no class terms except codes. exists_theorem proves that such classes exist: without it the
   theorems could be about nothing. *)
functor DefinitionsOf (
  (* in this order: each uses only those before it *)
  val relations : Inductive.relation list
  (* what the theorems assume about the fixed names *)
  val conditions : BaseLanguage.form list) =
struct
  local
    open BaseLanguage BasePairs BaseInference Inductive
    structure D = BaseTrees
    structure K = BasePedestal
  in
    fun class_name (r : relation) = "class" ^ #meta r
    fun tuple [a] = a | tuple (a :: ts) = pair a (tuple ts) | tuple [] = raise BASE "tuple"
    (* R (a, b, ...): the parts are sets, and the tuple is in the class c *)
    fun definition c [a] = mem a c
      | definition c ts = conj (conjs (List.map set ts)) (mem (tuple ts) c)
    fun put_definitions th =
      D.instance (List.map (fn (r : relation) =>
        let val xs = #params r @ #args r in (#meta r, xs, definition (v (class_name r)) (names xs)) end) relations) th
    fun define p =
      List.foldl (fn (r : relation, p) =>
        let val xs = #params r @ #args r in BaseLanguage.inst_meta (#meta r) xs (definition (v (class_name r)) (names xs)) p end) p relations

    (* the clause c, for the class s *)
    fun clause_for s (r : relation) (c : rule) =
      alls (#params r) (rule_form (fn ts => mem (tuple (names (#params r) @ ts)) s) c)
    fun closed s (r : relation) = define (conjs (List.map (clause_for s r) (#rules r)))
    fun least s r = all "q#" (Imp (closed (v "q#") r, all "s#" (Imp (mem (v "s#") s, mem (v "s#") (v "q#")))))

    (* ---- sets ---- *)
    fun parts_of [_] th = ([set_by th], th)
      | parts_of ts th = (split_conj (List.length ts) (D.conjE1 th), D.conjE2 th)
    fun join [_] _ inside = inside
      | join _ sets inside = D.conjI (conjs_intro sets) inside
    (* a premise (Cond p, th), th proves define p, says that some terms are sets *)
    fun sets_from (Cond (Meta (_, ts as _ :: _ :: _)), th) = #1 (parts_of ts th)
      | sets_from (_, th) = [th]
    fun set_among facts t =
      case List.find (fn th => D.concl th = set t) facts of SOME th => th | NONE => name_set facts t
    fun code_set_among facts u = code_set (set_among facts) u
    fun conds given = List.concat (List.map (fn (Rec _, _) => [] | p => sets_from p) given)

    fun number_of (r : relation) (c : rule) =
      let fun index n (d :: ds) = if #name (d : rule) = #name c then n else index (n + 1) ds | index _ [] = raise Empty
      in index 0 (#rules r) end

    (* ---- the clause as the proofs use it, from closed ---- *)
    fun prove_rule (r : relation) (c : rule) =
      let
        val s = v (class_name r)
        val ps = names (#params r)
        val hs = List.map (fn Rec us => define (holds r ps (List.map code us)) | Cond p => define p) (#prems c)
        val given = ListPair.zip (#prems c, List.map D.assume hs)
        val clause = List.nth (split_conj (List.length (#rules r)) (D.assume (closed s r)), number_of r c)
        val inside = mps (at (ps @ names (#vars c)) clause)
          (List.map (fn (Rec us, th) => #2 (parts_of (ps @ List.map code us) th) | (Cond _, th) => th) given)
        val facts = conds given @ List.concat (List.map (fn (Rec us, th) => #1 (parts_of (ps @ List.map code us) th) | _ => []) given)
        val ts = ps @ List.map code (#args c)
        val sets = case ts of [_] => [] | _ => List.map (set_among facts) ps @ List.map (code_set_among facts) (#args c)
      in generalise (#params r @ #vars c) hs (join ts sets inside) end

    (* equal tuples of sets have equal parts *)
    fun tuple_set [_] [s] = s
      | tuple_set (a :: ts) (s :: ss) = mps (at [a, tuple ts] pair_set) [s, tuple_set ts ss]
      | tuple_set _ _ = raise BASE "tuple_set"
    fun tuple_parts [_] [_] _ _ e = [e]
      | tuple_parts (a :: ts) (b :: us) (sa :: ss) (sb :: rs) e =
          let val both = mps (at [a, tuple ts, b, tuple us] pair_inj) [sa, tuple_set ts ss, sb, tuple_set us rs, e]
          in D.conjE1 both :: tuple_parts ts us ss rs (D.conjE2 both) end
      | tuple_parts _ _ _ _ _ = raise BASE "tuple_parts"

    (* h1 --> ... --> th, for the hypotheses of th *)
    fun close th = D.theorem (List.foldr (fn (h, th) => D.impI h th) th (D.hyps th))

    (* ---- an instance of the induction principle, from closed and least ----
       The class q0 has the tuples of the relation that have the property phi if their parameters are ps. *)
    fun prove_induction ({relation, ps, phi, outer, ...} : request) =
      let
        (* ps may be the names of the parameters: the clauses get parameters with other names *)
        val own = List.map (fn x => (x, x ^ "%")) (#params relation)
        val r : relation =
          {meta = #meta relation, params = List.map #2 own, args = #args relation,
           rules = List.map (put_rule (List.map (fn (x, y) => (x, v y)) own)) (#rules relation)}
        val s = v (class_name r)
        val n = List.length ps
        val ph = define o phi
        fun inner ts =
          conj (definition s ts) (List.foldr Imp (ph (List.drop (ts, n))) (ListPair.map (fn (a, b) => eq a b) (List.take (ts, n), ps)))
        val slots = List.map (fn x => x ^ "#") (#params r @ #args r)
        val simple = List.length slots = 1
        val q0 = class "s#" (if simple then inner [v "s#"]
                   else List.foldr (fn (x, p) => ex x p)
                          (conj (eq (v "s#") (tuple (names slots))) (conj (conjs (List.map set (names slots))) (inner (names slots)))) slots)
        fun enter ts sets th =
          if simple then mem_intro (set_by (D.conjE1 th)) q0 (hd ts) th else
          let
            val body = case q0 of Abs b => instantiate (tuple ts) b | _ => raise BASE "enter"
            fun intro _ [] = D.conjI (D.refl (tuple ts)) (D.conjI (conjs_intro sets) th)
              | intro p (t :: rest) = D.exI "m#" (instantiate (v "m#") (ex_body p)) t (intro (instantiate t (ex_body p)) rest)
          in mem_intro (tuple_set ts sets) q0 (tuple ts) (intro body ts) end
        fun leave ts sets th goal_of =     (* goal_of: from inner ts to the goal *)
          if simple then goal_of (mem_elim th) else
          let
            fun open_all th [] found = finish th (List.rev found)
              | open_all th (_ :: rest) found = obtain th (fn (x, th) => open_all th rest (x :: found))
            and finish th us =
              let
                val [e, sets2, th] = split_conj 3 th
                val eqs = tuple_parts ts us sets (split_conj (List.length us) sets2) e
                fun move _ [] th = th
                  | move k (e :: rest) th =
                      let val form = inner (List.take (ts, k) @ [v "m!"] @ List.drop (us, k + 1))
                      in move (k + 1) rest (D.subst "m!" form (sym e) th) end
              in goal_of (move 0 eqs th) end
          in open_all (mem_elim th) slots [] end

        val params = names (#params r)
        val eqs = ListPair.map (fn (a, b) => eq a b) (params, ps)
        (* one clause: h is its hypothesis (for the parameters ps) *)
        fun one (c : rule) =
          let
            val at_ps = put_rule (ListPair.zip (#params r, ps)) c
            val h = define (rule_form (fn ts => conj (holds r ps ts) (phi ts)) at_ps)
            val given = ListPair.zip (#prems c, List.map (fn Rec us => D.assume (mem (tuple (params @ List.map code us)) q0)
                                                          | Cond p => D.assume (define p)) (#prems c))
            val facts = conds given @ (if simple then List.map #2 given else [])
            val res = List.map code (#args c)
            val res_sets = if simple then [] else List.map (set_among facts) params @ List.map (code_set_among facts) (#args c)
            val inside = List.map (fn (Rec us, th) =>
                let val ts = params @ List.map code us
                in leave ts (if simple then [] else List.map (set_among facts) params @ List.map (code_set_among facts) us) th (fn th => th) end
              | (Cond _, th) => th) given
            (* Only this clause of the relation is a hypothesis here, not the whole definition: each step of the
               compiled proof carries its hypotheses along. *)
            val rule = prove_rule r c
            val in_relation = mps (at (params @ names (#vars c)) (D.assume (D.concl rule)))
              (ListPair.map (fn (Rec _, th) => D.conjE1 th | (Cond _, th) => th) (#prems c, inside))
            (* The property, for the parameters ps, is the hypothesis h. It is moved to the parameters of the
               clause by the equations params = ps: premises --> property, with marks for the parameters. *)
            fun premise_forms ps' (c : rule) = List.map (fn Rec us => conj (define (holds r ps' (List.map code us))) (ph (List.map code us)) | Cond p => define p) (#prems c)
            val marks = List.map (fn x => x ^ "!!") (#params r)
            val marked = put_rule (ListPair.zip (#params r, names marks)) c
            val z = List.foldr Imp (ph (List.map code (#args marked))) (premise_forms (names marks) marked)
            val hs_ps = premise_forms ps at_ps
            val z_ps = List.foldr (fn (p, th) => D.impI p th)
                         (D.conjE2 (mps (at (names (#vars c)) (D.assume h)) (List.map D.assume hs_ps))) hs_ps
            fun move _ [] th = th
              | move k (e :: rest) th =
                  let val values = List.tabulate (n, fn i => if i < k then List.nth (params, i) else if i = k then v "m!" else List.nth (ps, i))
                  in move (k + 1) rest (D.subst "m!" (subst (ListPair.zip (marks, values)) z) (sym (D.assume e)) th) end
            val property = mps (move 0 eqs z_ps)
              (ListPair.map (fn (Rec _, th) => D.conjI (D.conjE1 th) (mps (D.conjE2 th) (List.map D.assume eqs)) | (Cond _, th) => th) (#prems c, inside))
            val property = List.foldr (fn (e, th) => D.impI e th) property eqs
            val th = enter (params @ res) res_sets (D.conjI in_relation property)
            val th = generalise (#params r @ #vars c) (List.map (D.concl o #2) given) th
          in (h, mps (D.of_thm (close th)) (List.map (fn p => if p = D.concl rule then rule else D.assume p) (D.hyps th))) end
        val parts = List.map one (#rules r)
        val xs = names (#args r)
        val major = definition s (ps @ xs)
        val (sets, inside) = parts_of (ps @ xs) (D.assume major)
        val inq = mps (at [tuple (ps @ xs)] (mps (at [q0] (D.assume (least s r))) [conjs_intro (List.map #2 parts)])) [inside]
        val th = leave (ps @ xs) sets inq (fn th => mps (D.conjE2 th) (List.map D.refl ps))
      in generalise outer (List.map #1 parts) (generalise (#args r) [major] th) end

    (* ---- such classes exist ---- *)
    fun exists_theorem (r : relation) =
      let
        val ps = names (#params r)
        val C = closed (v "q#") r
        val c0 = class "s#" (all "q#" (Imp (C, mem (v "s#") (v "q#"))))
        fun one (c : rule) =
          let
            val given = ListPair.zip (#prems c, List.map (fn Rec us => D.assume (mem (tuple (ps @ List.map code us)) c0)
                                                          | Cond p => D.assume (define p)) (#prems c))
            val clause = List.nth (split_conj (List.length (#rules r)) (D.assume C), number_of r c)
            val inside = mps (at (ps @ names (#vars c)) clause)
              (List.map (fn (Rec _, th) => mps (at [v "q#"] (mem_elim th)) [D.assume C] | (Cond _, th) => th) given)
            val ts = ps @ List.map code (#args c)
            val facts = conds given @ (case ts of [_] => List.map #2 given | _ => [])
            val sets = List.map (set_among facts) ps @ List.map (code_set_among facts) (#args c)
          in generalise (#params r @ #vars c) (List.map (D.concl o #2) given)
               (mem_intro (tuple_set ts sets) c0 (tuple ts) (D.allI "q#" (D.impI C inside))) end
        val is_least = generalise ["q#"] [C]
          (D.allI "s#" (discharge (mem (v "s#") c0) (fn h => mps (at [v "q#"] (mem_elim h)) [D.assume C])))
      in D.exI "c#" (conj (closed (v "c#") r) (least (v "c#") r)) c0 (D.conjI (conjs_intro (List.map one (#rules r))) is_least) end

    (* ---- a theorem of the kernel ----
       th: a sequent with metavariables. Its hypotheses are lemmas, and "leaves": clauses, induction instances, facts
       about sets, and conditions. Each step of a compiled proof carries its premises along, so they must be few and short:
       1. All leaves together are one premise. The lemmas are proved from it, still with metavariables.
       2. Then the classes are put for the metavariables, and the leaves are proved from the definitions. *)
    (* theorems (premise --> h), each proved once *)
    fun from_premise (table : (form * D.sequent) list ref) premise h prove =
      let val th = case List.find (fn (p, _) => p = h) (!table) of
              SOME (_, th) => th
            | NONE => let val th = D.of_thm (D.theorem (D.impI premise (prove ()))) in (table := (h, th) :: !table; th) end
      in D.impE th (D.assume premise) end
    (* a conjunction as a premise: its parts, and a function that proves a sequent whose hypotheses are parts *)
    fun together parts =
      let
        val (premise, table) = (conjs parts, ref [])
        (* th: the conjunction of the parts from p on. Each rest is a theorem, so the next one takes few steps. *)
        fun split (p :: q :: more) th =
              (ignore (from_premise table premise p (fn () => D.conjE1 th));
               split (q :: more) (from_premise table premise (conjs (q :: more)) (fn () => D.conjE2 th)))
          | split [p] th = ignore (from_premise table premise p (fn () => th))
          | split [] _ = ()
        val _ = split parts (D.assume premise)
        fun part h = from_premise table premise h (fn () => raise BASE "conclude: not a part of the premise")
      in {premise = premise, prove = from_premise table premise, use = fn s => mps (D.of_thm (close s)) (List.map part (D.hyps s))} end

    val definitions = List.concat (List.map (fn r => [closed (v (class_name r)) r, least (v (class_name r)) r]) relations)
    val premises = definitions @ List.map define conditions
    val given = together premises
    fun leaf_proof h =
      let
        fun rule_proof [] = NONE
          | rule_proof ((r : relation, c : rule) :: more) = if rule_fact r (#name c) = h then SOME (prove_rule r c) else rule_proof more
        fun sets_proof () =
          case List.find (fn r : relation => sets_hyp (#meta r) = h) relations of
            NONE => raise BASE "conclude: a hypothesis has no proof"
          | SOME r => let val p = mem (v "x") (v (class_name r)) in D.allI "x" (D.impI p (set_by (D.assume p))) end
      in
        if List.exists (fn k => k = h) conditions then D.assume (define h) else
        case List.find (fn {hyp, ...} : request => hyp = h) (!requests) of
          SOME request => prove_induction request
        | NONE => (case rule_proof (List.concat (List.map (fn r => List.map (fn c => (r, c)) (#rules r)) relations)) of
                     SOME th => th | NONE => sets_proof ())
      end
    fun lemma_proof h = Option.map #2 (List.find (fn (p, _) => p = h) (!lemmas))
    (* the leaves of ths and of their lemmas; seen: the hypotheses found already *)
    fun leaves_of ths =
      let
        val (seen, found) = (ref [], ref [])
        fun visit h =
          if List.exists (fn p => p = h) (!seen) then () else
          (seen := h :: !seen; case lemma_proof h of SOME th => List.app visit (D.hyps th) | NONE => found := h :: !found)
      in (List.app (List.app visit o D.hyps) ths; List.rev (!found)) end
    (* theorems that are proved together share the premise, so each lemma is proved once *)
    fun conclude_all ths =
      let
        val leaves = leaves_of ths
        val {premise, prove, ...} = together leaves
        fun from_leaves th = mps (D.of_thm (close th)) (List.map (fn h =>
          prove h (fn () => case lemma_proof h of SOME th => from_leaves th | NONE => raise BASE "conclude: a leaf")) (D.hyps th))
        fun leaf h = #prove given (define h) (fn () => #use given (leaf_proof h))
        fun all_of [] = raise BASE "conclude: no leaves"
          | all_of [h] = leaf h
          | all_of (h :: more) = #prove given (define (conjs (h :: more))) (fn () => D.conjI (leaf h) (all_of more))
        val all = all_of leaves
      in List.map (fn th => D.impE (D.of_thm (put_definitions (D.theorem (D.impI premise (from_leaves th))))) all) ths end

    (* ---- the theorems for the user: closed theorems of the kernel of BASE ---- *)
    fun closed_theorem name hs th =
      let
        val th = D.theorem (generalise (free_names (List.foldr Imp (D.concl th) hs) @ !globals) hs th)
        val p = BasePedestal.concl th
      in if meta_free p andalso only_names [] p then (print ("\n@@BASE kernel theorem " ^ name ^ ", closed\n"); (name, th))
         else raise BASE (name ^ " is not closed") end
    (* all definitions and conditions, as one conjunction --> th *)
    fun about_the_classes theorems =
      ListPair.map (fn ((name, _), th) => closed_theorem name [#premise given] th) (theorems, conclude_all (List.map #2 theorems))
    fun existence () = List.map (fn r => closed_theorem ("exists_" ^ #meta r) [] (exists_theorem r)) relations
    (* small statements with the names xs and the hypotheses hs, that test the coded definitions *)
    fun examples xs hs all =
      let
        fun prepare (name, goal, th) =
          if D.concl th = goal then lemma (generalise xs hs th) else raise BASE ("example: another statement, " ^ name)
        val ths = conclude_all (List.map prepare all)
      in ListPair.app (fn ((name, _, _), th) =>
        (ignore (D.theorem (D.impI (#premise given) th)); print ("\n@@example " ^ name ^ "\n"))) (all, ths) end
  end
end;
