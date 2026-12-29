(* theory_chain/Stage00/workshop/inductive.ML: inductively defined relations between codes,
   proved about in BASE. Load after set_theory_prover/program/base/base_inference.ML.
   Untrusted: every theorem is checked by the kernel of BASE.

   A relation is a list of clauses. While a proof is made, the relation is a metavariable, and the proof
   uses only: the clauses, instances of the induction principle, and facts about codes. These are
   hypotheses of the sequents. definitions.ML puts the least class for the metavariable and proves them. *)
structure Inductive =
struct
  local
    open BaseLanguage BasePairs BaseInference
    structure D = BaseTrees
    structure K = BasePedestal
  in
    (* ---- codes in which each part occurs once ----
       code (a, b, c) of base_inference.ML is a nest of pairs, in which a and b occur several times: the
       code of a nested formula grows exponentially. node (a, b, c) is the same class, written with names
       for the parts: {s | ex u. u = a and ex v. v = b and ex w. w = c and s in code (u, v, w)}. *)
    val node_def =
      let val old = use_term code_def [v "u", v "v", v "k"]
      in abbreviate_term "node" ["a", "b", "c"]
           (class "s" (ex "u" (conj (eq (v "u") (v "a")) (ex "v" (conj (eq (v "v") (v "b"))
              (ex "k" (conj (eq (v "k") (v "c")) (mem (v "s") old)))))))) end
    fun node s t r = use_term node_def [s, t, r]
    val node_is_code =
      let
        val (a, b, c, s) = (v "a", v "b", v "c", v "s")
        val (new, old) = (node a b c, use_term code_def [a, b, c])
        val h = mem s new
        val inside = mem_elim (D.assume h)
        val to_old =
          let
            fun strip th k =     (* th: ex x. (x = t and p x). k gets p t *)
              case D.concl th of
                Imp (All (Imp (b, Bot)), Bot) =>
                  let val x = "n" ^ Int.toString (size_of th) in D.exE x (instantiate (v x) b) th
                        (let val both = D.assume (instantiate (v x) b)
                             val (e, p) = (D.conjE1 both, D.conjE2 both)
                         in k (D.subst x (D.concl p) e p) end) end
              | _ => raise BASE "node"
            and size_of th = let val n = ref 0 val _ = all_terms (fn _ => fn _ => (n := !n + 1; true)) 0 (D.concl th) in !n end
          in strip inside (fn th => strip th (fn th => strip th (fn th => th))) end
        val to_new =
          let
            val h = mem s old
            val Abs b0 = new
            fun intro p [] = D.assume h
              | intro p (t :: rest) =
                  (case p of
                     Imp (All (Imp (b, Bot)), Bot) =>
                       let val now = instantiate t b
                           val inner = D.conjI (D.refl t) (intro (#2 (D.conj_parts (D.assume now))) rest)
                       in D.exI "n!" (instantiate (v "n!") b) t inner end
                   | _ => raise BASE "node")
          in mem_intro (set_by (D.assume h)) new s (intro (instantiate s b0) [a, b, c]) end
        val same = D.allI "s" (D.conjI (D.impI (mem s old) to_new) (D.impI h to_old))
      in D.allI "a" (D.allI "b" (D.allI "c" (D.impE (at [old, new] (D.axiom "extensionality")) same))) end
    fun moved th a b c x p = D.subst x p (at [a, b, c] node_is_code) th
    val node_set =
      let val (a, b, c) = (v "a", v "b", v "c")
          val hs = [set a, set b, set c]
      in generalise ["a", "b", "c"] hs (moved (mps (at [a, b, c] code_is_set) (List.map D.assume hs)) a b c "m!" (set (v "m!"))) end
    val node_injective =
      let
        val [a, b, c, d, e, k] = List.map v ["a", "b", "c", "d", "e", "k"]
        val hs = List.map set [a, b, c, d, e, k]
        val h = eq (node a b c) (node d e k)
        val old_of = fn (a, b, c) => use_term code_def [a, b, c]
        val e1 = at [a, b, c] node_is_code     (* old = new *)
        val e2 = at [d, e, k] node_is_code
        val th = D.subst "m!" (eq (old_of (a, b, c)) (v "m!")) (D.assume h) e1
        val back = D.subst "m!" (eq (v "m!") (old_of (d, e, k))) e2 (D.refl (old_of (d, e, k)))
        val th = D.subst "m!" (eq (old_of (a, b, c)) (v "m!")) back th
      in generalise ["a", "b", "c", "d", "e", "k"] (hs @ [h]) (mps (at [a, b, c, d, e, k] code_injective) (List.map D.assume hs @ [th])) end
    val node_is_not_falsum =
      let
        val (a, b, c) = (v "a", v "b", v "c")
        val hs = [set a, set b, set c]
        val h = eq (node a b c) empty
        val th = D.subst "m!" (eq (use_term code_def [a, b, c]) (v "m!")) (D.assume h) (at [a, b, c] node_is_code)
      in generalise ["a", "b", "c"] (hs @ [h]) (mps (at [a, b, c] code_is_not_falsum) (List.map D.assume hs @ [th])) end
    (* The numbers in the codes: 0 is the empty class, n + 1 is {n}. {t} is written {s | s = t}, not as the pair
       {t, t}: a pair contains t twice, so the size of the numbers would double at each step. *)
    fun next t = class "s!" (eq (v "s!") t)
    fun tag 0 = empty | tag n = next (tag (n - 1))
    val next_set =
      let
        val (a, y) = (v "a", v "y")
        val (old, new) = (singleton a, next a)
        val (h, h') = (mem y old, mem y new)
        val there = D.impI h (mem_intro (set_by (D.assume h)) new y (BaseTableau.by [] [mem_elim (D.assume h)] (eq y a)))
        val back = D.impI h' (case old of Abs b => mem_intro (set_by (D.assume h')) old y (BaseTableau.by [] [mem_elim (D.assume h')] (instantiate y b)) | _ => raise BASE "next_set")
        val same = D.impE (at [old, new] (D.axiom "extensionality")) (D.allI "y" (D.conjI there back))
      in generalise ["a"] [set a] (D.subst "m!" (set (v "m!")) same (mps (at [a] singleton_set) [D.assume (set a)])) end
    fun tag_set 0 = empty_is_set
      | tag_set n = mps (at [tag (n - 1)] next_set) [tag_set (n - 1)]
    val next_injective =
      let val (a, b) = (v "a", v "b")
          val h = eq (next a) (next b)
          val inside = mem_intro (D.assume (set a)) (next a) a (D.refl a)
      in generalise ["a", "b"] [set a, h] (mem_elim (D.subst "m!" (mem a (v "m!")) (D.assume h) inside)) end
    val next_not_empty =
      let val a = v "a"
          val h = eq (next a) empty
          val inside = mem_intro (D.assume (set a)) (next a) a (D.refl a)
      in generalise ["a"] [set a, h] (mem_elim (D.subst "m!" (mem a (v "m!")) (D.assume h) inside)) end

    (* Codes. Var t: the code t itself.
       Formulas: Falsum, To (p, q): (p -> q), Atom i: the propositional letter i, Member (i, j): (i in j),
       Forall (i, p): (all i p). Truth, Neg, Con, Dis: the defined connectives "true", "not", "and", "or".
       Defined: a defined name without parameters. Named (d, l): the defined name d with the variables in the list l.
       Abstract (i, p): the class term {i | p}. Within (s, t): (s in t) for terms s and t; use atom to build it.
       Lists: Nil, Cons (a, l): the list l with a in front.
       Each compound code is a node with a number and two parts; shape and unshape are the only table of them.
       From here on "code" is this one, not that of base_inference.ML. *)
    datatype code = Var of term | Falsum | Atom of term | To of code * code
      | Truth | Neg of code | Con of code * code | Dis of code * code
      | Member of term * term | Forall of term * code | Nil | Cons of code * code | Defined | Named of term * code | Abstract of term * code | Within of code * code
    fun Not p = To (p, Falsum)                (* (p -> _|_), without the connective Neg *)
    datatype shape = Name of term | Zero | Node of int * code * code
    fun shape u =
      case u of
        Var t => Name t | Falsum => Zero | To (p, q) => Node (0, p, q) | Truth => Node (1, Falsum, Falsum)
      | Neg p => Node (2, p, Falsum) | Con (p, q) => Node (3, p, q) | Dis (p, q) => Node (4, p, q)
      | Atom i => Node (5, Var i, Falsum) | Forall (i, p) => Node (6, Var i, p) | Member (i, j) => Node (7, Var i, Var j)
      | Nil => Node (8, Falsum, Falsum) | Cons (a, l) => Node (9, a, l)
      | Defined => Node (10, Falsum, Falsum) | Named (d, l) => Node (11, Var d, l) | Abstract (i, p) => Node (12, Var i, p) | Within (s, t) => Node (7, s, t)
    fun code u = case shape u of Name t => t | Zero => empty | Node (n, a, b) => node (tag n) (code a) (code b)
    fun atom (Var a, Var b) = Member (a, b) | atom (s, t) = Within (s, t)
    fun unshape (n, a, b) =
      case n of
        0 => To (a, b) | 1 => Truth | 2 => Neg a | 3 => Con (a, b) | 4 => Dis (a, b) | 5 => Atom (code a)
      | 6 => Forall (code a, b) | 7 => atom (a, b) | 8 => Nil | 9 => Cons (a, b) | 10 => Defined | 11 => Named (code a, b) | 12 => Abstract (code a, b) | _ => raise BASE "unshape"
    (* f t for each Var t *)
    fun replace f u = case shape u of Name t => f t | Zero => Falsum | Node (n, a, b) => unshape (n, replace f a, replace f b)
    fun map_code f = replace (Var o f)
    fun code_set sets_of u =
      case shape u of
        Name t => sets_of t | Zero => empty_is_set
      | Node (n, a, b) => mps (at [tag n, code a, code b] node_set) [tag_set n, code_set sets_of a, code_set sets_of b]

    (* premises: Rec us, the relation itself holds for us (with the same parameters); Cond p *)
    datatype prem = Rec of code list | Cond of form
    type rule = {name : string, vars : string list, prems : prem list, args : code list}
    type relation = {meta : string, params : string list, args : string list, rules : rule list}

    val counter = ref 0
    fun fresh_name x = (counter := !counter + 1; x ^ "_" ^ Int.toString (!counter))
    fun holds (r : relation) ps ts = Meta (#meta r, ps @ ts)
    fun names xs = List.map v xs
    fun rule_form q ({vars, prems, args, ...} : rule) =
      alls vars (imps (List.map (fn Rec us => q (List.map code us) | Cond p => p) prems) (q (List.map code args)))
    fun put_rule pairs ({name, vars, prems, args} : rule) : rule =
      let val f = subst_term pairs
      in {name = name, vars = vars, args = List.map (map_code f) args,
          prems = List.map (fn Rec us => Rec (List.map (map_code f) us) | Cond p => Cond (subst pairs p)) prems} end
    fun find_rule (r : relation) name =
      case List.find (fn c : rule => #name c = name) (#rules r) of
        SOME c => c | NONE => raise BASE ("no clause " ^ name ^ " of " ^ #meta r)
    (* the clause as a hypothesis, and its instance *)
    fun rule_fact (r : relation) name = alls (#params r) (rule_form (holds r (names (#params r))) (find_rule r name))
    fun use_rule r name ps ts = at (ps @ ts) (D.assume (rule_fact r name))

    (* the names of classes that stay the same through all proofs; each theorem sets them in its logic.ML *)
    val globals : string list ref = ref []
    fun free_names p =
      let val found = ref []
          val _ = all_terms (fn _ => fn Free x => (if List.exists (fn y => y = x) (!found @ !globals) then ()
                                                   else found := !found @ [x]; true) | _ => true) 0 p
      in !found end

    (* A lemma is proved once. Its uses assume the statement; definitions.ML puts the proof in. *)
    val lemmas : (form * D.sequent) list ref = ref []
    fun lemma th =
      if List.null (free_names (D.concl th)) then (lemmas := (D.concl th, th) :: !lemmas; D.assume (D.concl th))
      else raise BASE "lemma: a free name"

    (* The induction principle for the property phi (a function of the arguments); closed.
       requests lists the instances used, for definitions.ML. *)
    type request = {relation : relation, ps : term list, phi : term list -> form, outer : string list, hyp : form}
    val requests : request list ref = ref []
    fun induction_form (r : relation) ps phi =
      let
        val pairs = ListPair.zip (#params r, ps)
        fun q ts = conj (holds r ps ts) (phi ts)
        val xs = #args r
      in imps (List.map (rule_form q o put_rule pairs) (#rules r)) (alls xs (Imp (holds r ps (names xs), phi (names xs)))) end
    (* step name facts hyps |- phi(result): facts are the premises, hyps the induction hypotheses *)
    fun induct (r : relation) ps phi step =
      let
        val inst = induction_form r ps phi
        val outer = free_names inst
        val hyp = alls outer inst
        val _ = if List.exists (fn {hyp = h, ...} : request => h = hyp) (!requests) then ()
                else requests := {relation = r, ps = ps, phi = phi, outer = outer, hyp = hyp} :: !requests
        val pairs = ListPair.zip (#params r, ps)
        fun one c0 =
          let
            val {name, vars, prems, args} = put_rule pairs c0
            fun prem (Rec us) =
                  let val ts = List.map code us
                      val h = conj (holds r ps ts) (phi ts)
                      val th = D.assume h
                  in (h, D.conjE1 th, SOME (D.conjE2 th)) end
              | prem (Cond p) = (p, D.assume p, NONE)
            val parts = List.map prem prems
            val inside = mps (use_rule r name ps (names vars)) (List.map #2 parts)
            val th = step name (List.map #2 parts) (List.mapPartial #3 parts)
            val _ = if D.concl th = phi (List.map code args) then () else raise BASE ("induct: wrong step " ^ name)
              val th = generalise vars (List.map #1 parts) (D.conjI inside th)
              (* each case is a lemma of its own: so its proof does not carry the other cases along *)
          in if List.all (List.null o free_names) (D.hyps th) then at (names outer) (lemma (generalise outer [] th)) else th end
      in mps (at (names outer) (D.assume hyp)) (List.map one (#rules r)) end

    (* ---- closed class terms as names: the proof search does not look into codes ---- *)
    fun hide table p =
      let
        fun closed t = all_term (fn d => fn Bound i => i < d | _ => true) 0 t
        fun go_t t =
          case t of
            Abs q => if closed t then
                       (case List.find (fn (u, _) => u = t) (!table) of
                          SOME (_, x) => Free x
                        | NONE => let val x = fresh_name "code" in (table := (t, x) :: !table; Free x) end)
                     else Abs (go q)
          | App (f, ts) => App (f, List.map go_t ts)
          | _ => t
        and go q =
          case q of
            In (a, b) => In (go_t a, go_t b) | Eq (a, b) => Eq (go_t a, go_t b) | Imp (a, b) => Imp (go a, go b)
          | All a => All (go a) | Meta (m, ts) => Meta (m, List.map go_t ts) | Bot => Bot
      in go p end
    fun ground facts goal =
      let
        val table = ref []
        val ps = List.map (hide table o D.concl) facts
        val g = hide table goal
        val th = BaseTableau.by [] (List.map D.assume ps) g
        val th = D.theorem (generalise (List.map #2 (!table)) ps th)
      in mps (at (List.map #1 (!table)) (D.of_thm th)) facts end

    (* ---- equations ---- *)
    fun sides th = case D.concl th of Eq (a, b) => (a, b) | _ => raise BASE "sides"
    fun sym th = let val (a, b) = sides th in D.subst "m!" (eq (v "m!") a) th (D.refl a) end
    (* p with the name x; e: a = b, th: p[a]. Gives p[b] *)
    fun rewrite x p e th = D.subst x p e th
    fun discharge p f = D.impI p (f (D.assume p))
    fun has facts p = List.exists (fn th => D.concl th = p) facts
    fun find_fact facts p =
      case List.find (fn th => D.concl th = p) facts of SOME th => th | NONE => raise BASE "find_fact"
    fun absurd goal bot = D.raa goal bot
    (* To prove goal, prove it with s for the name x, for each equation x = s. *)
    fun with_equations [] goal prove = prove goal
      | with_equations (e :: es) goal prove =
          let val (a, s) = sides e
              val x = case a of Free x => x | _ => raise BASE "with_equations: not a name"
              val th = with_equations es (subst [(x, s)] goal) prove
          in rewrite x goal (sym e) th end

    (* ---- sets: which names are sets follows from the facts ---- *)
    (* A relation with one argument and no parameter is a class of sets. *)
    fun sets_hyp m = all "x" (Imp (Meta (m, [v "x"]), set (v "x")))
    (* A relation with several arguments, parameters included, holds only for sets: the n-th is one. *)
    fun sets_hyp_at m arity n =
      let val xs = List.tabulate (arity, fn i => "x" ^ Int.toString i)
      in alls xs (Imp (Meta (m, names xs), set (v ("x" ^ Int.toString n)))) end
    fun name_set facts t =
      let
        fun try [] = raise BASE ("name_set: " ^ (case t of Free x => x | _ => "a term"))
          | try (th :: rest) =
              if D.concl th = set t then th else
              case D.concl th of
                In (s, _) => if s = t then set_by th else try rest
              | Meta (m, [s]) => if s = t then D.impE (D.allE t (D.assume (sets_hyp m))) th else try rest
              | Meta (m, ss) =>
                  let fun index _ [] = NONE | index n (s :: more) = if s = t then SOME n else index (n + 1) more
                  in case index 0 ss of
                       SOME n => D.impE (at ss (D.assume (sets_hyp_at m (List.length ss) n))) th | NONE => try rest end
              | _ => try rest
      in try facts end
    (* a fact about the code u itself is used first: then its parts need no proof *)
    fun code_is_a_set facts u =
      name_set facts (code u) handle BASE _ =>
      (case shape u of
         Name t => name_set facts t | Zero => empty_is_set
       | Node (n, a, b) => mps (at [tag n, code a, code b] node_set) [tag_set n, code_is_a_set facts a, code_is_a_set facts b])

    (* ---- different codes ---- *)
    fun tags_differ n m th =     (* th: tag n = tag m, n <> m. Gives falsity *)
      if n = 0 then tags_differ m n (sym th)
      else if m = 0 then mps (at [tag (n - 1)] next_not_empty) [tag_set (n - 1), th]
      else tags_differ (n - 1) (m - 1)
             (mps (at [tag (n - 1), tag (m - 1)] next_injective) [tag_set (n - 1), th])

    (* e: code s = code r. known: names of r that have a value, with the equations value = name.
       new: names of r that may still get one. Gives falsity, or the values and the equations left. *)
    datatype solution = Clash of D.sequent | Solved of (string * code * D.sequent) list * (code * code * D.sequent) list
    fun solve facts new (s, r, e) (values, left) =
      case (shape s, shape r) of
        (_, Name (t as Free x)) =>
          if List.exists (fn y => y = x) new andalso not (List.exists (fn (y, _, _) => y = x) values)
          then Solved ((x, s, e) :: values, left)
          else if s = r then Solved (values, left) else Solved (values, left @ [(s, r, e)])
      | (Name _, _) => Solved (values, left @ [(s, r, e)])
      | (_, Name _) => Solved (values, left @ [(s, r, e)])        (* a parameter of the relation, with a code put for it *)
      | (Zero, Zero) => Solved (values, left)
      | (Zero, Node (n, a, b)) =>
          Clash (mps (at [tag n, code a, code b] node_is_not_falsum) [tag_set n, code_is_a_set facts a, code_is_a_set facts b, sym e])
      | (Node (n, a, b), Zero) =>
          Clash (mps (at [tag n, code a, code b] node_is_not_falsum) [tag_set n, code_is_a_set facts a, code_is_a_set facts b, e])
      | (Node (n, a, b), Node (m, c, d)) =>
          let
            val set_of = code_is_a_set facts
            val parts = mps (at [tag n, code a, code b, tag m, code c, code d] node_injective)
                          [tag_set n, set_of a, set_of b, tag_set m, set_of c, set_of d, e]
          in
            if n <> m then Clash (tags_differ n m (D.conjE1 parts))
            else case solve facts new (a, c, D.conjE1 (D.conjE2 parts)) (values, left) of
                   Clash th => Clash th
                 | Solved found => solve facts new (b, d, D.conjE2 (D.conjE2 parts)) found
          end

    (* ---- case analysis ---- *)
    fun ex_body p = case p of Imp (All (Imp (b, Bot)), Bot) => b | _ => raise BASE "ex_body"
    fun split_conj 1 th = [th] | split_conj n th = D.conjE1 th :: split_conj (n - 1) (D.conjE2 th)
    fun case_form (r : relation) ps xs (c0 : rule) =
      let
        (* xs may contain the names of the clause: its variables get names of their own *)
        val own = List.map (fn x => (x, v (x ^ "!"))) (#vars c0)
        val {prems, args, ...} = put_rule (own @ ListPair.zip (#params r, ps)) c0
        val vars = List.map (fn x => x ^ "!") (#vars c0)
      in List.foldr (fn (x, p) => ex x p)
           (conjs (List.map (fn Rec us => holds r ps (List.map code us) | Cond p => p) prems @
                   ListPair.map (fn (x, u) => eq x (code u)) (xs, args))) vars end
    fun disjs [p] = p | disjs (p :: ps) = disj p (disjs ps) | disjs [] = Bot
    fun disj_intro ps n th =   (* th proves the n-th of ps *)
      case ps of
        [_] => th
      | p :: rest => if n = 0 then D.impI (neg p) (absurd (disjs rest) (D.impE (D.assume (neg p)) th))
                     else D.impI (neg p) (disj_intro rest (n - 1) th)
      | [] => raise BASE "disj_intro"
    val case_theorems : (string * D.sequent) list ref = ref []
    (* params, args: the relation holds --> one of its clauses gives it *)
    fun case_theorem (r : relation) =
      case List.find (fn (m, _) => m = #meta r) (!case_theorems) of
        SOME (_, th) => th
      | NONE =>
          let
            val ps = names (#params r)
            fun phi xs = disjs (List.map (case_form r ps xs) (#rules r))
            fun index name [] _ = raise BASE "index"
              | index name ((c : rule) :: cs) n = if #name c = name then n else index name cs (n + 1)
            (* The disjunction is proved for names ys, from the equations ys = result; then the result
               is put for ys. So no result has to be found under a quantifier. *)
            fun step name facts _ =
              let
                val {vars, args, ...} = find_rule r name
                val ts = List.map code args
                val ys = List.map (fn _ => fresh_name "y") ts
                val hs = List.map D.concl facts @ ListPair.map (fn (y, t) => eq (v y) t) (ys, ts)
                fun intro p [] = conjs_intro (List.map D.assume hs)
                  | intro p (x :: rest) = let val q = instantiate (v x) (ex_body p) in D.exI x q (v x) (intro q rest) end
                val forms = List.map (case_form r ps (names ys)) (#rules r)
                val n = index name (#rules r) 0
                val th = disj_intro forms n (intro (List.nth (forms, n)) vars)
                val th = D.theorem (generalise ys hs th)
              in mps (at ts (D.of_thm th)) (facts @ List.map D.refl ts) end
            val th = induct r ps phi step
            val th = lemma (List.foldr (fn (x, th) => D.allI x th) th (#params r))
            val _ = case_theorems := (#meta r, th) :: !case_theorems
          in th end

    (* th: ex x. p. k gets a new name and p for it, and proves goal *)
    fun obtain th k =
      let val x = fresh_name "o"
          val p = instantiate (v x) (ex_body (D.concl th))
      in D.exE x p th (k (v x, D.assume p)) end
    (* major: the relation holds for ps and args (codes). facts: what is known about the names in them.
       k name prems left proves goal, for each clause that is possible: prems are its premises, with
       the values of its variables put in; left are the equations between codes that remain. *)
    fun cases (r : relation) ps (args : code list) facts major goal k =
      let
        val th = D.impE (at (ps @ List.map code args) (case_theorem r)) major
        fun one (c0 : rule) =
          let
            val new = List.map (fn x => (x, fresh_name x)) (#vars c0)
            val renamed = put_rule (List.map (fn (x, y) => (x, v y)) new) {name = #name c0, vars = [], prems = #prems c0, args = #args c0}
            val c = put_rule (ListPair.zip (#params r, ps)) renamed
            val d = case_form r ps (List.map code args) c0
            fun open_ex p [] = body (D.assume p)
              | open_ex p ((_, y) :: rest) =
                  let val q = instantiate (v y) (ex_body p) in D.exE y q (D.assume p) (open_ex q rest) end
            and body th =
              let
                val n = List.length (#prems c)
                val all_parts = split_conj (n + List.length args) th
                val (prems, eqs) = (List.take (all_parts, n), List.drop (all_parts, n))
                val known = prems @ facts
                fun run ([], found) = Solved found
                  | run ((s, res, e) :: more, found) =
                      case solve known (List.map #2 new) (s, res, e) found of
                        Clash th => Clash th | Solved found => run (more, found)
              in
                case run (ListPair.map (fn ((s, res), e) => (s, res, e)) (ListPair.zip (args, #args c), eqs), ([], [])) of
                  Clash bot => absurd goal bot
                | Solved (values, left) =>
                    let
                      val pairs = List.map (fn (x, s, _) => (x, code s)) values
                      fun put_values th = List.foldl (fn ((x, _, e), th) =>
                        if occurs x (D.concl th) then rewrite x (D.concl th) (sym e) th else th) th values
                      (* a formula variable of a clause stands as Var; its value may be a compound code *)
                      val put_u = replace (fn t => case t of
                          Free x => (case List.find (fn (y, _, _) => y = x) values of SOME (_, s, _) => s | NONE => Var t)
                        | _ => Var (subst_term pairs t))
                    in k (#name c0) (List.map put_values prems)
                         (List.map (fn (s, res, e) => (s, put_u res, put_values e)) left) end
              end
          in open_ex d new end
        val parts = List.map (fn c => (case_form r ps (List.map code args) c, one c)) (#rules r)
        fun elim th [(d, g)] = D.impE (D.impI d g) th
          | elim th ((d, g) :: rest) =
              elim (D.impE th (D.impI d (D.impE (D.assume (neg goal)) g))) rest
          | elim _ [] = raise BASE "cases"
      in case parts of [_] => elim th parts | _ => D.raa goal (D.impE (D.assume (neg goal)) (elim th parts)) end

    (* ---- r holds for the compound code u: by the clause for its outermost sign, and so on down to the names ----
       r has one argument and no parameter. facts: what is known about the names in u, and the conditions. *)
    fun form (r : relation) facts u =
      let
        val goal = holds r [] [code u]
        fun match (pattern, u) found =
          case (shape pattern, shape u, found) of
            (_, _, NONE) => NONE
          | (Name (Free x), _, SOME pairs) => SOME ((x, u) :: pairs)
          | (Zero, Zero, _) => found
          | (Node (n, a, b), Node (m, c, d), _) => if n = m then match (b, d) (match (a, c) found) else NONE
          | _ => NONE
        fun first [] = raise BASE ("form: nothing known, " ^ #meta r)
          | first ((c : rule) :: rest) =
              (case match (hd (#args c), u) (SOME []) of
                 NONE => first rest
               | SOME found =>
                   let
                     val values = List.map (fn x => case List.find (fn (y, _) => x = y) found of
                         SOME (_, u) => u | NONE => raise BASE "form: a variable of the clause") (#vars c)
                     val {prems, ...} = put_rule (ListPair.zip (#vars c, List.map code values)) {name = #name c, vars = [], prems = List.filter (fn Cond _ => true | _ => false) (#prems c), args = []}
                     fun value (Var (Free x)) = #2 (Option.valOf (List.find (fn (y, _) => x = y) found))
                       | value _ = raise BASE "form: a premise"
                     fun prove (Rec us :: more) conds = form r facts (value (hd us)) :: prove more conds
                       | prove (Cond _ :: more) (Cond p :: conds) = find_fact facts p :: prove more conds
                       | prove _ _ = []
                   in mps (use_rule r (#name c) [] (List.map code values)) (prove (#prems c) prems) end)
      in if has facts goal then find_fact facts goal else first (#rules r) end
  end
end;
