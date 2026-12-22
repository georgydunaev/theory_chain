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
    structure K = BaseKernel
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
            val in_relation = mps (at (params @ names (#vars c)) (prove_rule r c))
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
          in (h, generalise (#params r @ #vars c) (List.map (D.concl o #2) given) th) end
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
       th: a sequent with metavariables. Its hypotheses are clauses, induction instances, facts about
       sets, and those in keep. The result: definitions of the classes --> keep --> th. *)
    fun close th = D.theorem (List.foldr (fn (h, th) => D.impI h th) th (D.hyps th))
    (* the proofs found so far: a hypothesis, and a sequent that proves it with the definitions put in *)
    val proved : (form * D.sequent) list ref = ref []
    fun conclude keep th =
      let
        val hs = List.filter (fn h => not (List.exists (fn k => k = h) keep)) (D.hyps th)
        val main = D.of_thm (put_definitions (D.theorem (generalise [] (hs @ keep) th)))
        fun rule_proof h =
          let fun first [] = NONE
                | first ((r : relation, c : rule) :: more) = if rule_fact r (#name c) = h then SOME (prove_rule r c) else first more
          in first (List.concat (List.map (fn r => List.map (fn c => (r, c)) (#rules r)) relations)) end
        fun sets_proof h =
          case List.find (fn r : relation => sets_hyp (#meta r) = h) relations of
            NONE => NONE
          | SOME r => let val p = mem (v "x") (v (class_name r)) in SOME (D.allI "x" (D.impI p (set_by (D.assume p)))) end
        fun find_proof h =
          case List.find (fn (p, _) => p = h) (!lemmas) of
            SOME (_, th) => conclude keep th
          | NONE =>
          case List.find (fn {hyp, ...} : request => hyp = h) (!requests) of
            SOME request => prove_induction request
          | NONE =>
          case (rule_proof h, sets_proof h) of
            (SOME th, _) => th | (_, SOME th) => th | _ => raise BASE "conclude: a hypothesis has no proof"
        fun proof_of h =
          case List.find (fn (p, _) => p = h) (!proved) of
            SOME (_, th) => th
          | NONE =>
              let val s = find_proof h
                  val th = mps (D.of_thm (close s)) (List.map D.assume (D.hyps s))
              in (proved := (h, th) :: !proved; th) end
      in mps (mps main (List.map proof_of hs)) (List.map (D.assume o define) keep) end

    (* ---- the theorems for the user: closed theorems of the kernel of BASE ---- *)
    fun closed_theorem name hs th =
      let
        val th = D.theorem (generalise (free_names (List.foldr Imp (D.concl th) hs) @ !globals) hs th)
        val p = BaseKernel.concl th
      in if meta_free p andalso only_names [] p then (print ("\n@@BASE kernel theorem " ^ name ^ ", closed\n"); (name, th))
         else raise BASE (name ^ " is not closed") end
    val definitions = List.concat (List.map (fn r => [closed (v (class_name r)) r, least (v (class_name r)) r]) relations)
    fun about_the_classes (name, th) = closed_theorem name (definitions @ List.map define conditions) (conclude conditions th)
    fun existence () = List.map (fn r => closed_theorem ("exists_" ^ #meta r) [] (exists_theorem r)) relations
    (* a small statement with the names xs and the hypotheses hs, that tests the coded definitions *)
    fun example xs hs (name, goal, th) =
      if D.concl th <> goal then raise BASE ("example: another statement, " ^ name) else
      (ignore (conclude conditions (lemma (generalise xs hs th))); print ("\n@@example " ^ name ^ "\n"))
  end
end;
