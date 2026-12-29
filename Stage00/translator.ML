(* theory_chain/Stage00/translator.ML: from proofs in BASE to proofs in Stage00, or in a later stage. Load after
   kernel.ML, in the workshop. Untrusted: the result is a theorem of the kernel of the stage.

   Formulas. BASE has "=", class terms {y | p} and numbers for bound variables; Stage00 has only names.
     s = t          becomes  for all y: y in s if and only if y in t
     x in {y | p}   becomes  d(x, ...), where d is a defined name: d(y, ...) abbreviates (Set y) and p
     {y | p} in u   becomes  there is a c with c = {y | p}, and c in u
   Proofs. A proof in BASE is a term: assumptions, modus ponens, implication introduction,
   generalisation, axioms, and references to theorems that were proved before. It is translated by
   recursion. A statement without assumptions is proved once; later uses refer to it. *)

(* the stage that the proofs are translated to; it has all theorems of Stage00 *)
signature STAGE =
sig
  type theorem
  val statement : theorem -> Language.formula
  val stage00 : Kernel.theorem -> theorem
  val modus_ponens : theorem -> theorem -> theorem
  val generalisation : Language.variable -> theorem -> theorem
  (* rules for assumptions, if the stage has them: assume and discharge. Otherwise compile removes the assumptions *)
  val with_assumptions : ((Language.formula -> theorem) * (Language.formula -> theorem -> theorem)) option
  val prefix : string                                      (* of the names that are defined *)
end;

functor TranslatorTo (Stage : STAGE) =
struct
  (* the kernel of Stage00, with theorems of the stage *)
  structure Kernel =
  struct
    open Kernel
    type theorem = Stage.theorem
    val (statement, modus_ponens, generalisation) = (Stage.statement, Stage.modus_ponens, Stage.generalisation)
    fun weakening x = Stage.stage00 (Kernel.weakening x)
    fun frege x = Stage.stage00 (Kernel.frege x)
    fun double_negation x = Stage.stage00 (Kernel.double_negation x)
    fun instantiation x = Stage.stage00 (Kernel.instantiation x)
    fun quantified_implication x = Stage.stage00 (Kernel.quantified_implication x)
    fun comprehension x = Stage.stage00 (Kernel.comprehension x)
    fun define x = Stage.stage00 (Kernel.define x)
    val (extensionality, pairing, empty_set) =
      (Stage.stage00 Kernel.extensionality, Stage.stage00 Kernel.pairing, Stage.stage00 Kernel.empty_set)
  end
  structure L = Language
  structure B = BaseLanguage
  structure D = BaseTrees
  exception TRANSLATE of string

  (* ---- 1. Formulas of Stage00, each stored once: equal formulas have equal numbers ----
     A quantifier binds "#n", where n is its height, so equal formulas up to the names of bound variables
     are equal, and a variable without "#" is free for every other (FFI). *)
  datatype formula = F of {id : int, form : L.formula, height : int, names : string list, view : view}
  and view = Bot | In of string * string | Imp of formula * formula | All of string * formula | Def of string * string list
  fun id (F {id, ...}) = id
  fun form (F {form, ...}) = form
  fun height (F {height, ...}) = height
  fun names (F {names, ...}) = names                       (* the free variables, sorted *)
  fun view (F {view, ...}) = view
  fun same p q = id p = id q
  fun merge ([], ys) = ys
    | merge (xs, []) = xs
    | merge (x :: xs, y :: ys) =
        (case String.compare (x, y) of
           EQUAL => x :: merge (xs, ys) | LESS => x :: merge (xs, y :: ys) | GREATER => y :: merge (x :: xs, ys))
  (* the names of a part, if the whole has the same ones: most formulas share the list with their parts *)
  fun one_of [] zs = zs
    | one_of (xs :: more) zs = if PolyML.pointerEq (xs, zs) orelse xs = zs then xs else one_of more zs
  fun merge_shared (xs, ys) = if PolyML.pointerEq (xs, ys) then xs else one_of [xs, ys] (merge (xs, ys))
  fun has x p = List.exists (fn y => y = x) (names p)

  val slots = 200003
  fun index h = Word.toInt (Word.mod (h, Word.fromInt slots))
  fun mix (a, b) = Word.xorb (Word.* (a, 0w1000003), b)
  fun hash_string s = CharVector.foldl (fn (c, h) => mix (h, Word.fromInt (Char.ord c))) 0w7 s
  fun hash_strings xs = List.foldl (fn (x, h) => mix (h, hash_string x)) 0w3 xs
  val store : formula list array = Array.array (slots, [])
  val count = ref 0
  fun same_view (Bot, Bot) = true
    | same_view (In p, In q) = p = q
    | same_view (Imp (a, b), Imp (c, d)) = same a c andalso same b d
    | same_view (All (x, a), All (y, b)) = x = y andalso same a b
    | same_view (Def p, Def q) = p = q
    | same_view _ = false
  fun intern v =
    let
      fun word p = Word.fromInt (id p)
      val i = index (case v of
          Bot => 0w1 | In (a, b) => hash_strings [a, b] | Imp (p, q) => mix (word p + 0w17, word q)
        | All (x, p) => mix (hash_string x + 0w31, word p) | Def (d, xs) => hash_strings (d :: xs))
      val bucket = Array.sub (store, i)
    in
      case List.find (fn p => same_view (view p, v)) bucket of
        SOME p => p
      | NONE =>
          let
            val (f, h, ns) = case v of
                Bot => (L.False, 0, [])
              | In (a, b) => (L.In (a, b), 0, merge ([a], [b]))
              | Imp (p, q) => (L.Implies (form p, form q), Int.max (height p, height q), merge_shared (names p, names q))
              | All (x, p) => (L.Forall (x, form p), height p + 1, one_of [names p] (List.filter (fn y => y <> x) (names p)))
              | Def (d, xs) => (L.Defined (d, xs), 0, List.foldl (fn (x, ys) => merge ([x], ys)) [] xs)
            val _ = count := !count + 1
            val p = F {id = !count, form = f, height = h, names = ns, view = v}
          in (Array.update (store, i, p :: bucket); p) end
    end
  val bot = intern Bot
  fun mem a b = intern (In (a, b))
  fun imp p q = intern (Imp (p, q))
  fun raw x p = intern (All (x, p))
  fun def d xs = intern (Def (d, xs))
  fun load f = case f of
      L.False => bot | L.In (a, b) => mem a b | L.Implies (p, q) => imp (load p) (load q)
    | L.Forall (x, p) => raw x (load p) | L.Defined (d, xs) => def d xs

  (* the variable t for the free variable x *)
  fun put t x p =
    let
      val table : (int * formula) list array = Array.array (31, [])
      fun value a = if a = x then t else a
      fun go p =
        if not (has x p) then p else
        let val i = id p mod 31 in
          case List.find (fn (n, _) => n = id p) (Array.sub (table, i)) of
            SOME (_, q) => q
          | NONE =>
              let val q = case view p of
                      Bot => p | In (a, b) => mem (value a) (value b) | Imp (a, b) => imp (go a) (go b)
                    | All (y, a) => raw y (go a) | Def (d, xs) => def d (List.map value xs)
              in (Array.update (table, i, (id p, q) :: Array.sub (table, i)); q) end
        end
    in if t = x then p else go p end
  fun bound p = "#" ^ Int.toString (height p + 1)
  fun all x p = let val y = bound p in raw y (put y x p) end
  fun inst t p = case view p of All (y, a) => put t y a | _ => raise TRANSLATE "inst: not universal"
  fun neg p = imp p bot
  fun conj p q = neg (imp p (neg q))
  fun iff p q = conj (imp p q) (imp q p)
  fun ex x p = neg (all x (neg p))
  val fresh_count = ref 0
  fun fresh () = (fresh_count := !fresh_count + 1; "x@" ^ Int.toString (!fresh_count))

  (* ---- 2. Proofs in Stage00: terms with assumptions ---- *)
  datatype proof = Proof of {hyps : formula list, concl : formula, term : term}
  and term =
      Hyp
    | Known of unit -> Kernel.theorem
    | Ap of proof * proof
    | Lam of formula * proof
    | Gen of string * proof
  fun hyps (Proof {hyps, ...}) = hyps
  fun concl (Proof {concl, ...}) = concl
  fun member p ps = List.exists (same p) ps
  fun join ps qs = if List.null qs then ps else ps @ List.filter (fn q => not (member q ps)) qs
  fun node hs p t = Proof {hyps = hs, concl = p, term = t}
  fun assume p = node [p] p Hyp
  fun known p f = node [] p (Known f)
  fun impI p a = node (List.filter (fn q => not (same p q)) (hyps a)) (imp p (concl a)) (Lam (p, a))
  fun impE f a =
    case view (concl f) of
      Imp (p, q) => if same p (concl a) then node (join (hyps f) (hyps a)) q (Ap (f, a)) else raise TRANSLATE "impE: another premise"
    | _ => raise TRANSLATE "impE: not an implication"
  fun allI x a =
    if List.exists (has x) (hyps a) then raise TRANSLATE ("allI: " ^ x) else node (hyps a) (all x (concl a)) (Gen (x, a))

  (* ---- 3. Steps of the kernel ---- *)
  val steps = ref 0
  fun tick x = (steps := !steps + 1; x)
  (* Most steps are only means to an end, so their formulas are not stored: these functions take formulas of the kernel. *)
  fun mp a b = tick (Kernel.modus_ponens a b)               (* p,  p -> q *)
  fun k p q = tick (Kernel.weakening (p, q))
  fun s p q r = tick (Kernel.frege (p, q, r))
  fun dn p = known (imp (neg (neg p)) p) (fn () => tick (Kernel.double_negation (form p)))
  (* theorems without assumptions, by the number of the statement *)
  val theorems : (int * Kernel.theorem) list array = Array.array (slots, [])
  fun find p = Option.map #2 (List.find (fn (n, _) => n = id p) (Array.sub (theorems, id p mod slots)))
  (* The same theorem, with (form p) itself as its statement and no copy of it: p -> p gives p. So the stored theorems
     share their formulas, and a long proof needs much less memory. *)
  fun stored_once p th =
    if PolyML.pointerEq (Kernel.statement th, form p) then th else
    let val q = form p
        val i = L.Implies (q, q)
    in mp th (mp (k q q) (mp (k q i) (s q i q))) end
  fun once p f =
    case find p of
      SOME th => th
    | NONE => let val th = stored_once p (f ()) val i = id p mod slots
              in (Array.update (theorems, i, (id p, th) :: Array.sub (theorems, i)); th) end

  fun lift g p th = mp th (k p g)                           (* p  gives  g -> p *)
  fun under g p q f a = mp a (mp f (s g p q))               (* g -> (p -> q),  g -> p *)
  fun compose g p q a f = under g p q (lift g (L.Implies (p, q)) f) a       (* g -> p,  p -> q *)

  (* small proofs without "all": theorems, numbered assumptions, modus ponens. lam removes an assumption *)
  datatype small = Th of Kernel.theorem | Assumed of int * L.formula | App of small * small
  fun says a = case a of
      Th th => Kernel.statement th
    | Assumed (_, p) => p
    | App (f, _) => (case says f of L.Implies (_, q) => q | _ => raise TRANSLATE "says")
  fun uses n a = case a of Th _ => false | Assumed (m, _) => m = n | App (f, x) => uses n f orelse uses n x
  fun lam (n, p) a =
    if not (uses n a) then App (Th (k (says a) p), a)
    else case a of
      App (f, x) =>
        (case says f of
           L.Implies (q, r) => App (App (Th (s p q r), lam (n, p) f), lam (n, p) x)
         | _ => raise TRANSLATE "lam")
    | _ => let val pp = L.Implies (p, p) in App (App (Th (s p pp p), Th (k p pp)), Th (k p p)) end
  fun run a = case a of Th th => th | App (f, x) => mp (run x) (run f) | _ => raise TRANSLATE "run: an assumption is left"
  fun identity p = run (lam (1, form p) (Assumed (1, form p)))
  local
    fun and_form p q = L.And (p, q)
    fun app f xs = List.foldl (fn (x, f) => App (f, x)) f xs
    fun dn_step p = Th (tick (Kernel.double_negation p))
  in
    fun first_step p q =
      let val (c, a, b, n) = ((1, and_form p q), (2, p), (3, q), (4, L.Not p))
      in run (lam c (App (dn_step p, lam n (App (Assumed c, lam a (lam b (App (Assumed n, Assumed a)))))))) end
    fun second_step p q =
      let val (c, a, n) = ((1, and_form p q), (2, p), (4, L.Not q))
      in run (lam c (App (dn_step q, lam n (App (Assumed c, lam a (Assumed n)))))) end
    fun pair_step p q =
      let val (a, b, h) = ((1, p), (2, q), (3, L.Implies (p, L.Not q)))
      in run (lam a (lam b (lam h (app (Assumed h) [Assumed a, Assumed b])))) end
  end
  fun first p q = known (imp (conj p q) p) (fn () => first_step (form p) (form q))
  fun second p q = known (imp (conj p q) q) (fn () => second_step (form p) (form q))
  fun pair p q = known (imp p (imp q (conj p q))) (fn () => pair_step (form p) (form q))

  (* (all x p) -> p[t/x]  for the formula q = (all x p) *)
  fun instance t q =
    case view q of
      All (y, a) => known (imp q (put t y a)) (fn () => tick (Kernel.instantiation (t, y, form a)))
    | _ => raise TRANSLATE "instance"
  (* p(x)  gives  (all #n p(#n)) *)
  fun generalise x p th =
    let val (y, th) = (bound p, tick (Kernel.generalisation x th))
    in if y = x then th else tick (Kernel.generalisation y (mp th (tick (Kernel.instantiation (y, x, form p))))) end

  (* Assumptions h1, ..., hn become one premise ((h1 and h2) and ...). A context is that premise and, for
     each assumption, a function that proves premise -> assumption. *)
  type context = (formula * (formula * (unit -> Kernel.theorem)) list) option
  fun delay f = let val r = ref NONE in fn () => case !r of SOME x => x | NONE => let val x = f () in (r := SOME x; x) end end
  fun extend (NONE : context) p : context = SOME (p, [(p, fn () => identity p)])
    | extend (SOME (g, table)) p =
        let val c = conj g p
            val to_g = delay (fn () => first_step (form g) (form p))
        in SOME (c, (p, delay (fn () => second_step (form g) (form p))) ::
             List.map (fn (h, f) => (h, delay (fn () => compose (form c) (form g) (form h) (to_g ()) (f ())))) table) end
  fun context_of hs = List.foldl (fn (h, c) => extend c h) NONE hs
  fun look table h = case List.find (fn (q, _) => same q h) table of
      SOME (_, f) => f () | NONE => raise TRANSLATE "compile: an assumption is missing"

  (* in a stage with assumptions: each rule is one step, except that a bound variable gets its name "#n" *)
  fun compile_with (rules as (assume, discharge)) (a as Proof {hyps = hs, concl = p, term}) =
    let
      fun step () = case term of
          Hyp => tick (assume (form p))
        | Known f => f ()
        | Ap (f, x) => mp (compile_with rules x) (compile_with rules f)
        | Lam (q, b) => tick (discharge (form q) (compile_with rules b))
        | Gen (x, b) => generalise x (concl b) (compile_with rules b)
    in if List.null hs then once p step else step () end
  (* in Stage00 *)
  fun compile (ctx : context) (a as Proof {hyps = hs, concl = p, term}) =
    if List.null hs then
      once p (fn () => case term of
          Known f => f ()
        | Ap (f, x) => mp (compile NONE x) (compile NONE f)
        | Lam (q, b) => if member q (hyps b) then compile (extend NONE q) b else lift (form q) (form (concl b)) (compile NONE b)
        | Gen (x, b) => generalise x (concl b) (compile NONE b)
        | Hyp => raise TRANSLATE "compile")
    else
      let
        val (g, table) = case ctx of SOME c => c | NONE => raise TRANSLATE "compile: no context"
        (* the part a under its own, smaller premise c *)
        fun own () =
          let
            fun tuple [] _ = raise TRANSLATE "tuple"
              | tuple [h] NONE = (h, look table h)
              | tuple (h :: rest) NONE = tuple rest (SOME (h, look table h))
              | tuple [] (SOME x) = x
              | tuple (h :: rest) (SOME (c, th)) =
                  tuple' rest (conj c h, let val (g, d, h') = (form g, form (conj c h), form h) in under g h' d (compose g (form c) (L.Implies (h', d)) th (pair_step (form c) h')) (look table h) end)
            and tuple' [] x = x
              | tuple' hs x = tuple hs (SOME x)
            val (c, th) = tuple hs NONE
          in compose (form g) (form c) (form p) th (compile (context_of hs) a) end
        fun smaller () = 4 * List.length hs < List.length table
      in
        case term of
          Hyp => look table p
        | Known _ => raise TRANSLATE "compile"
        | Ap (f, x) =>
            if smaller () then own ()
            else if List.null (hyps f) then compose (form g) (form (concl x)) (form p) (compile ctx x) (compile NONE f)
            else under (form g) (form (concl x)) (form p) (compile ctx f)
                   (if List.null (hyps x) then lift (form g) (form (concl x)) (compile NONE x) else compile ctx x)
        | Lam (q, b) =>
            if smaller () then own ()
            else if member q (hyps b) then
              let val (g', q', c, r) = (form g, form q, form (conj g q), form (concl b))
                  val th = mp (lift q' (L.Implies (c, r)) (compile (extend ctx q) b)) (s q' c r)       (* (q -> c) -> (q -> r) *)
              in compose g' (L.Implies (q', c)) (L.Implies (q', r)) (pair_step g' q') th end
            else compose (form g) (form (concl b)) (form p) (compile ctx b) (k (form (concl b)) (form q))
        | Gen (x, b) =>
            if has x g then own ()
            else
              let val q = concl b
                  val y = bound q
                  val th = tick (Kernel.generalisation x (compile ctx b))
                  val open_all = raw x q
                  val th = mp th (tick (Kernel.quantified_implication (x, form g, form q)))
                  fun rename () =
                    mp (tick (Kernel.generalisation y (tick (Kernel.instantiation (y, x, form q)))))
                       (tick (Kernel.quantified_implication (y, form open_all, form (put y x q))))
              in compose (form g) (form open_all) (form p) th (once (imp open_all p) rename) end
      end
  fun theorem a =
    if List.null (hyps a) then (case Stage.with_assumptions of NONE => compile NONE a | SOME rules => compile_with rules a)
    else raise TRANSLATE "theorem: assumptions are left"

  (* ---- 4. Derived rules ---- *)
  fun allE t a = impE (instance t (concl a)) a
  fun raa p a = impE (dn p) (impI (neg p) a)
  fun parts p = case view p of
      Imp (a, _) => (case view a of
          Imp (p, b) => (case view b of Imp (q, _) => (p, q) | _ => raise TRANSLATE "parts") | _ => raise TRANSLATE "parts")
    | _ => raise TRANSLATE "parts"
  fun conjI a b = impE (impE (pair (concl a) (concl b)) a) b
  fun conjE1 a = let val (p, q) = parts (concl a) in impE (first p q) a end
  fun conjE2 a = let val (p, q) = parts (concl a) in impE (second p q) a end
  (* a proves the body of the goal (ex x p) at t *)
  fun none_of goal = case view goal of Imp (n, _) => n | _ => raise TRANSLATE "not an existence statement"
  fun exI goal t a = let val n = none_of goal in impI n (impE (allE t (assume n)) a) end
  (* the body of an existence statement at x *)
  fun witness x goal = case view (inst x (none_of goal)) of Imp (p, _) => p | _ => raise TRANSLATE "witness"
  (* from (ex x p), and a, which uses the assumption p at x *)
  fun exE e x a =
    let val q = concl a
    in raa q (impE e (allI x (impI (witness x (concl e)) (impE (assume (neg q)) a)))) end

  (* tautologies: "all" and atoms are not opened. refute gives _|_ from the facts *)
  fun refute todo atoms =
    case todo of
      [] =>
        let     (* only atoms, negated atoms and implications that wait for a decision *)
          val waiting = List.filter (fn f => case view (concl f) of Imp (_, q) => not (same q bot) | _ => false) atoms
        in case waiting of
             [] => raise TRANSLATE "not a tautology"
           | f :: _ =>
               let
                 val rest = List.filter (fn g => not (same (concl g) (concl f))) atoms
                 val (p, q) = case view (concl f) of Imp x => x | _ => raise TRANSLATE "refute"
                 val left = raa p (refute [assume (neg p)] rest)
                 val right = impI q (refute [assume q] rest)
               in impE right (impE f left) end
        end
    | f :: todo =>
        let
          fun fact p = List.find (fn g => same (concl g) p) (atoms @ todo)
          fun keep () = refute todo (f :: atoms)
          val c = concl f
        in
          if same c bot then f
          else if List.exists (fn g => same (concl g) c) atoms then refute todo atoms
          else case fact (neg c) of
            SOME n => impE n f
          | NONE =>
              (case view c of
                 Imp (p, q) =>
                   (case fact p of
                      SOME a => bind (impE f a) (fn b => refute (b :: todo) atoms)
                    | NONE =>
                        if same q bot then
                          (case view p of
                             Imp (a, b) =>          (* not (a -> b)  gives  a  and  not b *)
                               let val na = neg a
                                   val h = impE f (impI a (raa_or_bot b (impE (assume na) (assume a))))
                                   val left = raa a h
                                   val right = impI b (impE f (impI a (assume b)))
                               in bind left (fn left => bind right (fn right => refute (left :: right :: todo) atoms)) end
                           | _ => wake f todo atoms)
                        else (case fact (neg q) of
                                SOME n => bind (impI p (impE n (impE f (assume p)))) (fn b => refute (b :: todo) atoms)
                              | NONE => keep ()))
               | _ => wake f todo atoms)
        end
  and raa_or_bot b a = if same b bot then a else impE (dn b) (impI (neg b) a)
  (* a new literal: implications that wait may now be used *)
  and wake f todo atoms =
    let val (waiting, literals) = List.partition (fn g => case view (concl g) of Imp (_, q) => not (same q bot) | _ => false) atoms
    in refute (todo @ waiting) (f :: literals) end
  (* A proof term has no sharing, so a fact that is used often is named: it is proved once and then assumed. *)
  and bind a f = case a of
      Proof {term = Hyp, ...} => f a
    | Proof {hyps = [], ...} => f (known (concl a) (fn () => theorem a))
    | _ => impE (impI (concl a) (f (assume (concl a)))) a
  fun from_facts facts goal =
    let fun go [] facts = refute (facts @ (if same goal bot then [] else [assume (neg goal)])) []
          | go (f :: rest) facts = bind f (fn f => go rest (facts @ [f]))
        val a = go facts []
    in if same goal bot then a else raa goal a end
  (* the rule f as a theorem: from its premises to its conclusion *)
  fun rule1 f a =
    let val p = concl a val b = impI p (f (assume p)) in impE (known (concl b) (fn () => theorem b)) a end
  fun rule2 f a b =
    let val (p, q) = (concl a, concl b)
        val c = impI p (impI q (f (assume p) (assume q)))
    in impE (impE (known (concl c) (fn () => theorem c)) a) b end
  fun iff_refl p = known (iff p p) (fn () => theorem (conjI (impI p (assume p)) (impI p (assume p))))
  fun by_iff e a = impE (conjE1 e) a                        (* p <-> q,  p *)
  fun back e a = impE (conjE2 e) a                          (* p <-> q,  q *)
  fun sides e = case view (#1 (parts (concl e))) of Imp x => x | _ => raise TRANSLATE "sides"
  fun is_refl e = let val (p, q) = sides e in same p q end
  val sym = rule1 (fn e => conjI (conjE2 e) (conjE1 e))
  fun trans e f =
    if is_refl e then f else if is_refl f then e else
    rule2 (fn e => fn f =>
      let val ((p, _), (_, r)) = (sides e, sides f)
      in conjI (impI p (by_iff f (by_iff e (assume p)))) (impI r (back e (back f (assume r)))) end) e f
  (* p <-> p',  q <-> q'  give  (p -> q) <-> (p' -> q') *)
  fun iff_imp e f =
    let val ((p, p'), (q, q')) = (sides e, sides f)
        val (g, h) = (imp p q, imp p' q')
    in
      if is_refl e andalso is_refl f then iff_refl g else
      rule2 (fn e => fn f =>
        conjI (impI g (impI p' (by_iff f (impE (assume g) (back e (assume p'))))))
              (impI h (impI p (back f (impE (assume h) (by_iff e (assume p))))))) e f
    end
  fun iff_neg e = iff_imp e (iff_refl bot)
  fun iff_conj e f = iff_neg (iff_imp e (iff_neg f))
  fun iff_iff e f =
    let fun both e f = iff_conj (iff_imp e f) (iff_imp f e)
    in if is_refl e andalso is_refl f then both e f else rule2 both e f end
  fun iff_all x e =
    let val (p, q) = sides e
        val (g, h) = (all x p, all x q)
    in
      if same p q then iff_refl g else
      rule1 (fn e =>
        conjI (impI g (allI x (by_iff (allE x e) (allE x (assume g)))))
              (impI h (allI x (back (allE x e) (allE x (assume h)))))) (allI x e)
    end
  fun iff_ex x e = iff_neg (iff_all x (iff_neg e))

  (* the same formula with other names for the bound variables *)
  fun rename a goal =
    if same (concl a) goal then a
    else case (view (concl a), view goal) of
      (Imp (p, q), Imp (p', q')) => impI p' (rename (impE a (rename (assume p') p)) q')
    | (All _, All (y, q)) =>
        let val x = fresh ()
            val b = rename (allE x a) (inst x goal)
            val g = allI x b
        in if same (concl g) goal then g
           else         (* a goal whose bound variable is not "#n" *)
             node (hyps g) goal (Ap (known (imp (concl g) goal) (fn () =>
               let val th = tick (Kernel.instantiation (y, #1 (binder (concl g)), form (#2 (binder (concl g)))))
               in mp (tick (Kernel.generalisation y th)) (tick (Kernel.quantified_implication (y, form (concl g), form q))) end), g)) end
    | _ => raise TRANSLATE "rename"
  and binder p = case view p of All x => x | _ => raise TRANSLATE "binder"

  (* ---- 5. Formulas and class terms of BASE ---- *)
  fun depth_name d = "@" ^ Int.toString d
  fun set x = ex "@s" (mem x "@s")
  (* the class term with every occurrence of a free name replaced by a place, and these names in order *)
  fun shape p =
    let
      val found = ref []
      fun term t = case t of
          B.Free x => (found := x :: !found; B.Free "") | B.Abs q => B.Abs (go q) | B.Bound _ => t
        | B.App (f, _) => raise TRANSLATE ("function symbol " ^ f)
      and go p = case p of
          B.Bot => p
        | B.In (s, t) => let val s = term s in B.In (s, term t) end
        | B.Eq (s, t) => let val s = term s in B.Eq (s, term t) end
        | B.Imp (a, b) => let val a = go a in B.Imp (a, go b) end
        | B.All a => B.All (go a)
        | B.Meta (m, _) => raise TRANSLATE ("metavariable " ^ m)
      val q = go p
    in (q, List.rev (!found)) end
  fun fill p xs =
    let
      val rest = ref xs
      fun next () = case !rest of x :: xs => (rest := xs; x) | [] => raise TRANSLATE "fill"
      fun term t = case t of B.Free _ => B.Free (next ()) | B.Abs q => B.Abs (go q) | _ => t
      and go p = case p of
          B.In (s, t) => let val s = term s in B.In (s, term t) end
        | B.Eq (s, t) => let val s = term s in B.Eq (s, term t) end
        | B.Imp (a, b) => let val a = go a in B.Imp (a, go b) end
        | B.All a => B.All (go a)
        | _ => p
    in go p end
  fun hash_form p =
    let fun term t = case t of B.Free x => hash_string x | B.Bound n => Word.fromInt n + 0w5 | B.Abs q => mix (0w11, go q) | B.App (f, _) => hash_string f
        and go p = case p of
            B.Bot => 0w2 | B.In (s, t) => mix (mix (0w3, term s), term t) | B.Eq (s, t) => mix (mix (0w13, term s), term t)
          | B.Imp (a, b) => mix (mix (0w19, go a), go b) | B.All a => mix (0w23, go a)
          | B.Meta (m, ts) => List.foldl (fn (t, h) => mix (h, term t)) (hash_string m) ts
    in go p end

  type definition = {name : string, equivalence : Kernel.theorem, params : string list}
  val classes : (B.form * definition) list array = Array.array (4001, [])
  val class_count = ref 0
  fun name_of d t = B.instantiate (B.Free (depth_name d)) t
  (* only to save time: it is emptied when it is long, because each entry keeps a copy of its formula *)
  val formulas : ((B.form * int) * formula) list array = Array.array (50021, [])
  val formula_count = ref 0
  fun remember i entry =
    (if !formula_count < 50000 then formula_count := !formula_count + 1
     else (formula_count := 0; Array.modify (fn _ => []) formulas);
     Array.update (formulas, i, entry :: Array.sub (formulas, i)))

  fun tr d p =
    let val i = Word.toInt (Word.mod (hash_form p, 0w50021)) in
      case List.find (fn ((q, e), _) => d = e andalso p = q) (Array.sub (formulas, i)) of
        SOME (_, q) => q
      | NONE =>
          let
            val q = case p of
                B.Bot => bot
              | B.Imp (a, b) => imp (tr d a) (tr d b)
              | B.All a => all (depth_name d) (tr (d + 1) (name_of d a))
              | B.Eq (s, t) => let val y = depth_name d in all y (iff (elem y s) (elem y t)) end
              | B.In (B.Free x, t) => elem x t
              | B.In (s, t) => let val y = depth_name d in ex y (conj (tr (d + 1) (B.Eq (B.Free y, s))) (elem y t)) end
              | B.Meta (m, _) => raise TRANSLATE ("metavariable " ^ m)
          in (remember i ((p, d), q); q) end
    end
  (* x in t *)
  and elem x t =
    case t of
      B.Free y => mem x y
    | B.Abs p => let val (d, xs) = class_of p in def (#name d) (x :: xs) end
    | _ => raise TRANSLATE "elem"
  and class_of p =
    let
      val (q, xs) = shape p
      val i = Word.toInt (Word.mod (hash_form q, 0w4001))
    in
      case List.find (fn (r, _) => r = q) (Array.sub (classes, i)) of
        SOME (_, d) => (d, xs)
      | NONE =>
          let
            val params = List.tabulate (List.length xs, fn n => "p@" ^ Int.toString (n + 1))
            val body = conj (set "p@0") (tr 0 (B.instantiate (B.Free "p@0") (fill q params)))
            val _ = class_count := !class_count + 1
            val name = Stage.prefix ^ "class" ^ Int.toString (!class_count)
            val d = {name = name, params = "p@0" :: params, equivalence = tick (Kernel.define (name, "p@0" :: params, form body))}
          in (Array.update (classes, i, (q, d) :: Array.sub (classes, i)); (d, xs)) end
    end
  fun T p = tr 0 p

  (* x in {y | p}  <->  (Set x) and p(x) *)
  fun unfold x p =
    let
      val (d, xs) = class_of p
      val goal = iff (def (#name d) (x :: xs)) (conj (set x) (T (B.instantiate (B.Free x) p)))
      fun go (t, a) = allE t a
      val start = known (load (Kernel.statement (#equivalence d))) (fn () => #equivalence d)
    in known goal (fn () => once goal (fn () => theorem (rename (List.foldl go start (x :: xs)) goal))) end

  (* ---- 6. Equal classes in the same formula ---- *)
  (* The axiom th of the kernel, with the names "#n" for its bound variables. The kernel calls them a, b, ...; a variable
     b of a proof would be captured if it were put for a. *)
  fun load_clean f = case f of
      L.Implies (p, q) => imp (load_clean p) (load_clean q) | L.Forall (x, p) => all x (load_clean p) | _ => load f
  fun axiom_of th =
    let val goal = load_clean (Kernel.statement th)
    in known goal (fn () => once goal (fn () => theorem (rename (known (load (Kernel.statement th)) (fn () => th)) goal))) end

  (* e proves a = b (the same elements). eqv p q: p <-> q, where q has b for some a in p *)
  fun eqv (c as (a, b, e)) p q =
    if p = q then iff_refl (T p)
    else case (p, q) of
      (B.Imp (p1, p2), B.Imp (q1, q2)) => iff_imp (eqv c p1 q1) (eqv c p2 q2)
    | (B.All p, B.All q) =>
        let val x = fresh () in iff_all x (eqv c (B.instantiate (B.Free x) p) (B.instantiate (B.Free x) q)) end
    | (B.Eq (s, t), B.Eq (s', t')) =>
        let val x = fresh () in iff_all x (iff_iff (elements c s s' x) (elements c t t' x)) end
    | (B.In (s, t), B.In (s', t')) => trans (right c s t t') (left c s s' t')
    | _ => raise TRANSLATE "eqv"
  (* x in s <-> x in t *)
  and elements (c as (a, b, e)) s t x =
    if s = t then iff_refl (elem x s)
    else if s = a andalso t = b then allE x e
    else case (s, t) of
      (B.Abs p, B.Abs q) =>
        let val i = eqv c (B.instantiate (B.Free x) p) (B.instantiate (B.Free x) q)
        in trans (unfold x p) (trans (iff_conj (iff_refl (set x)) i) (sym (unfold x q))) end
    | _ => raise TRANSLATE "elements"
  and right c s t t' =
    if t = t' then iff_refl (T (B.In (s, t)))
    else case s of
      B.Free x => elements c t t' x
    | _ => let val x = fresh () in iff_ex x (iff_conj (iff_refl (T (B.Eq (B.Free x, s)))) (elements c t t' x)) end
  and left (c as (a, b, e)) s s' t =
    if s = s' then iff_refl (T (B.In (s, t)))
    else case (s, s') of
      (B.Abs _, B.Abs _) =>
        let val (x, y) = (fresh (), fresh ())
        in iff_ex x (iff_conj (iff_all y (iff_iff (iff_refl (mem y x)) (elements c s s' y))) (iff_refl (elem x t))) end
    | (B.Free x, B.Free y) =>
        if not (s = a andalso s' = b) then raise TRANSLATE "left" else
        (case t of
           B.Abs p => trans (unfold x p) (trans
             (eqv c (B.conj (B.set s) (B.instantiate s p)) (B.conj (B.set s') (B.instantiate s' p))) (sym (unfold y p)))
         | B.Free u => conjI (extensional x y u e) (bind (flip e) (extensional y x u))
         | _ => raise TRANSLATE "left")
    | (B.Free x, B.Abs _) =>
        if not (s = a andalso s' = b) then raise TRANSLATE "left" else
        let
          val (here, there) = (T (B.In (s, t)), T (B.In (s', t)))
          val y = fresh ()
          val h = witness y there
          val y_is_x = let val z = fresh () in allI z (trans (allE z (conjE1 (assume h))) (sym (allE z e))) end
        in conjI (impI here (exI there x (conjI e (assume here))))
                 (impI there (exE (assume there) y (bind y_is_x (fn e => by_iff (left (B.Free y, s, e) (B.Free y) s t) (conjE2 (assume h)))))) end
    | (B.Abs _, B.Free _) => if s = a andalso s' = b then bind (flip e) (fn e => sym (left (b, a, e) s' s t)) else raise TRANSLATE "left"
    | _ => raise TRANSLATE "left"
  and flip e = let val z = fresh () in allI z (sym (allE z e)) end
  and extensional x y u e =
    let
      val at = allE y (allE x (axiom_of Kernel.extensionality))
      val premise = case view (concl at) of Imp (p, _) => p | _ => raise TRANSLATE "extensional"
    in allE u (impE at (rename e premise)) end

  (* there is a class x with x = {y | p} *)
  fun comprehension p =
    let
      val (a, x) = ("@a", "@x")
      val inside = T (B.instantiate (B.Free x) p)
      val th = known (load (L.Exists (a, L.Forall (x, L.Iff (L.In (x, a), L.And (L.Set x, form inside))))))
                 (fn () => tick (Kernel.comprehension (a, x, form inside)))
      val plain = ex a (all x (iff (mem x a) (conj (set x) inside)))
      val goal = ex a (T (B.Eq (B.Free a, B.Abs p)))
      val h = witness a plain
      val named = allI x (trans (allE x (assume h)) (sym (unfold x p)))
    in known goal (fn () => once goal (fn () => theorem (exE (rename th plain) a (exI goal a named)))) end

  (* ---- 7. The axioms ---- *)
  (* the term that was put for the outermost bound variable of p, to give q *)
  exception DIFFERENT
  fun put_term p q =
    let
      val found = ref NONE
      fun term d (B.Bound n) t =
            if n = d then (case !found of NONE => found := SOME t | SOME u => if t = u then () else raise DIFFERENT)
            else if t = B.Bound n then () else raise DIFFERENT
        | term d (B.Abs p) (B.Abs q) = go (d + 1) p q
        | term _ s t = if s = t then () else raise DIFFERENT
      and go d p q = case (p, q) of
          (B.Bot, B.Bot) => ()
        | (B.In (s, t), B.In (s', t')) => (term d s s'; term d t t')
        | (B.Eq (s, t), B.Eq (s', t')) => (term d s s'; term d t t')
        | (B.Imp (a, b), B.Imp (a', b')) => (go d a a'; go d b b')
        | (B.All a, B.All a') => go (d + 1) a a'
        | _ => raise DIFFERENT
    in (go 0 p q; SOME (Option.getOpt (!found, B.Free "@any"))) handle DIFFERENT => NONE end

  (* (all p) -> p[t] *)
  fun instantiation p t =
    let val premise = T (B.All p) in
      case t of
        B.Free x => instance x premise
      | B.Abs q =>
          let
            val x = fresh ()
            val h = T (B.Eq (B.Free x, t))
            val e = eqv (B.Free x, t, assume h) (B.instantiate (B.Free x) p) (B.instantiate t p)
          in impI premise (exE (comprehension q) x (by_iff e (allE x (assume premise)))) end
      | _ => raise TRANSLATE "instantiation"
    end
  fun leibniz a b p q =
    let val h = T (B.Eq (a, b)) in impI h (conjE1 (eqv (a, b, assume h) p q)) end

  (* a statement that holds by propositional logic after its "all"s are removed, and by the definitions of
     the class terms in it *)
  fun atoms p = case view p of Imp (a, b) => atoms a @ atoms b | Def _ => [p] | _ => []
  val unfoldings : B.form list ref = ref []
  fun class_terms p =
    let fun term t = case t of B.Abs q => [q] | _ => [] in
      case p of B.In (B.Free x, B.Abs q) => [(x, q)] | B.Imp (a, b) => class_terms a @ class_terms b | _ => [] end
  (* The laws that nearly every proof uses, for formulas of any length: no part of the formulas is looked at *)
  fun law p =
    case view p of
      Imp (a, c) =>
        let
          fun of_negation n =                                  (* a is (n -> falsity) *)
            case view n of
              Imp (x, m) =>
                if same m bot then (if same x c then SOME (known p (fn () => tick (Kernel.double_negation (form x)))) else NONE)
                else (case view m of
                    Imp (y, b) => if not (same b bot) then NONE else if same x c then SOME (first x y) else if same y c then SOME (second x y) else NONE
                  | _ => NONE)
            | _ => NONE
        in case (view a, view c) of
            (_, Imp (q, r)) => if same a r then SOME (known p (fn () => k (form a) (form q))) else
              (case view a of Imp (n, b) => if same b bot then of_negation n else NONE | _ => NONE)
          | (Imp (n, b), _) => if same b bot then of_negation n else NONE
          | _ => NONE end
    | _ => NONE
  fun direct p =
    case law (T p) of SOME a => a | NONE =>
    case p of
      B.All q => let val x = fresh () in allI x (direct (B.instantiate (B.Free x) q)) end
    | B.Eq (s, t) => if s = t then let val x = fresh () in allI x (iff_refl (elem x s)) end else raise TRANSLATE "direct: ="
    | _ => (tautology_now (T p) handle TRANSLATE _ =>
              from_facts (List.map (fn (x, q) => unfold x q) (class_terms p)) (T p))
  and tautology_now p = from_facts [] p

  (* {a, b} is a set, and the empty class is a set: from the axioms of Stage00 *)
  fun is_set_by goal x named inside =       (* x = t and Set x  give  Set t;  goal is Set t *)
    let val y = fresh ()
    in exE inside y (exI goal y (exI (witness y goal) x (conjI named (assume (witness y (concl inside)))))) end
  val pairing_statement = BasePedestal.concl (D.theorem BasePairs.upair_set)
  val singleton_statement = BasePedestal.concl (D.theorem BasePairs.singleton_set)
  val empty_statement = BasePedestal.concl (D.theorem BasePairs.empty_is_set)
  fun pairing () =
    let
      val (a, b, c, x) = (fresh (), fresh (), fresh (), fresh ())
      val (fa, fb) = (B.Free a, B.Free b)
      val pair_term = B.upair fa fb
      val body = case pair_term of B.Abs p => p | _ => raise TRANSLATE "pairing"
      val (sa, sb) = (T (B.set fa), T (B.set fb))
      val at = allE b (allE a (axiom_of Kernel.pairing))
      val goal = T (B.set pair_term)
      val raw_form = concl at
      val (r1, rest) = case view raw_form of Imp x => x | _ => raise TRANSLATE "pairing"
      val (r2, there) = case view rest of Imp x => x | _ => raise TRANSLATE "pairing"
      val exists = impE (impE at (rename (assume sa) r1)) (rename (assume sb) r2)
      val same_as = fn t => T (B.Eq (B.Free x, t))
      val clean = ex c (conj (set c) (all x (iff (mem x c) (imp (neg (same_as fa)) (same_as fb)))))
      val h = witness c clean
      val y = "@s"
      val is_set = impI (mem x c) (exI (set x) c (assume (mem x c)))
      val named = allI x (from_facts [allE x (conjE2 (assume h)), is_set, unfold x body] (iff (mem x c) (elem x pair_term)))
      val inside = is_set_by goal c named (conjE1 (assume h))
      val result = allI a (allI b (impI sa (impI sb (exE (rename exists clean) c inside))))
    in result end
  fun empty_set () =
    let
      val (c, x) = (fresh (), fresh ())
      val clean = ex c (conj (set c) (all x (neg (mem x c))))
      val h = witness c clean
      val named = allI x (from_facts [allE x (conjE2 (assume h)), unfold x B.Bot] (iff (mem x c) (elem x (B.Abs B.Bot))))
    in exE (rename (axiom_of Kernel.empty_set) clean) c
         (is_set_by (T empty_statement) c named (conjE1 (assume h))) end

  (* BASE proves this with the axiom of Tarski, which Stage00 does not have *)
  fun singleton () =
    let val x = fresh ()
        val at = allE x (allE x (known (T pairing_statement) (fn () => once (T pairing_statement) (fn () => theorem (pairing ())))))
        val h = T (B.set (B.Free x))
    in allI x (impI h (impE (impE at (assume h)) (assume h))) end

  (* ---- 8. Proofs ---- *)
  type metas = (string * string list * B.form) list
  fun put_metas (ms : metas) p = List.foldl (fn ((m, xs, q), p) => B.inst_meta m xs q p) p ms
  (* The earliest origin of each statement. It refers only to theorems that were made before it, so references
     never form a circle. *)
  val origins : (B.form * D.origin) list array = Array.array (1009, [])
  fun slot p = Word.toInt (Word.mod (hash_form p, 0w1009))
  fun origin p = Option.map #2 (List.find (fn (q, _) => q = p) (Array.sub (origins, slot p)))
  val entered = ref 0
  fun enter_new_origins () =
    let
      val n = List.length (!D.history)
      val new = List.take (!D.history, n - !entered)
      (* A proof that uses its own statement only repeats a theorem that the kernel of BASE made directly from
         an axiom: no origin. *)
      fun uses p (D.Seq (_, q, t, _)) =
        case t of
          D.Hyp => false | D.Th _ => p = q | D.Ap (a, b) => uses p a orelse uses p b
        | D.Lam (_, a) => uses p a | D.Gen (_, a) => uses p a
      fun repeats (p, D.Proved a) = uses p a
        | repeats (p, D.Instance (q, _)) = p = q
      fun enter (p, a) =
        if Option.isSome (origin p) orelse repeats (p, a) then () else Array.update (origins, slot p, (p, a) :: Array.sub (origins, slot p))
    in (entered := n; List.app enter (List.rev new)) end
  val failures : B.form list ref = ref []

  fun axiom p =
    let
      fun attempt [] reasons = (failures := p :: !failures;
            raise TRANSLATE ("this axiom is not recognised: " ^ String.concatWith "; " (List.rev reasons)))
        | attempt (f :: fs) reasons = (f () handle TRANSLATE m => attempt fs (m :: reasons))
      val ways = case p of
          B.Imp (B.Eq (a, b), B.Imp (q, r)) => [fn () => leibniz a b q r]
        | B.Imp (B.All (B.Imp (g, q)), B.Imp (g', B.All q')) =>
            if g = g' andalso q = q' then
              [fn () => let val (h, x) = (T (B.All (B.Imp (g, q))), fresh ())
                        in impI h (impI (T g) (allI x (impE (allE x (assume h)) (assume (T g))))) end] else []
        | _ => []
      val ways = ways @ (case p of
          B.Imp (B.All q, r) => (case put_term q r of SOME t => [fn () => instantiation q t] | NONE => [])
        | _ => [])
      val a = attempt (ways @ [fn () => direct p]) []
    in if same (concl a) (T p) then a else raise TRANSLATE "axiom: another statement" end

  (* The theorems of BASE that are translated already. The other tables (store, theorems, formulas) can be emptied between
     two theorems: then a long proof does not fill the memory. *)
  val results : (B.form * Kernel.theorem) list array = Array.array (1009, [])
  fun result p = Option.map #2 (List.find (fn (q, _) => q = p) (Array.sub (results, slot p)))
  val count_before = ref 0
  fun forget () =
    if !count - !count_before < 3000000 then () else
    let
      fun empty table = Array.modify (fn _ => []) table
      val i = index 0w1                                       (* the place of bot, which stays the same formula *)
    in (empty store; empty theorems; empty formulas; Array.update (store, i, [bot]); count_before := !count) end

  (* statements that BASE proves with other axioms *)
  fun own_proof p =
    if p = pairing_statement then SOME (pairing ())
    else if p = singleton_statement then SOME (singleton ())
    else if p = empty_statement then SOME (empty_set ()) else NONE
  fun reference (ms : metas) p =
    let
      val q = T (put_metas ms p)
      fun prove () =
        case (own_proof p, result (put_metas ms p)) of
          (SOME a, _) => a
        | (_, SOME th) => known q (fn () => th)
        | _ =>
            (case origin p of
               SOME (D.Instance (source, more)) => reference (List.map (fn (m, xs, r) => (m, xs, put_metas ms r)) more) source
             | SOME (D.Proved (a as D.Seq (_, _, t, _))) =>
                 (case t of D.Th _ => axiom (put_metas ms p) | _ => inside ms a)
             | NONE => axiom (put_metas ms p))
    in known q (fn () => once q (fn () => theorem (prove ()))) end
  (* a part without assumptions is a theorem of its own: it is proved once, all others refer to it *)
  and translate (ms : metas) (a as D.Seq (hs, p, t, _)) =
    case (hs, t) of
      ([], D.Th _) => reference ms p
    | ([], _) =>
        let val q = T (put_metas ms p)
        in known q (fn () => once q (fn () =>
             case own_proof p of SOME b => theorem b | NONE => theorem (inside ms a))) end
    | _ => inside ms a
  and inside ms (D.Seq (_, p, t, _)) =
    case t of
      D.Hyp => assume (T (put_metas ms p))
    | D.Th _ => reference ms p
    | D.Ap (f, a) => impE (translate ms f) (translate ms a)
    | D.Lam (q, a) => impI (T (put_metas ms q)) (translate ms a)
    | D.Gen (x, a) => allI x (translate ms a)

  (* the theorem of BASE as a theorem of Stage00 *)
  fun from_base th =
    let
      fun has_meta p = case p of
          B.Meta _ => true | B.Imp (a, b) => has_meta a orelse has_meta b | B.All a => has_meta a
        | B.In (s, t) => in_term s orelse in_term t | B.Eq (s, t) => in_term s orelse in_term t | B.Bot => false
      and in_term t = case t of B.Abs p => has_meta p | B.App (_, ts) => List.exists in_term ts | _ => false
      (* a quick hash: of the outermost signs only *)
      fun outline 0 _ = 0w1
        | outline n p =
            let fun term t = case t of B.Free x => Word.fromInt (String.size x) + 0w5 | B.Bound i => Word.fromInt i + 0w40 | B.Abs q => mix (0w11, outline (n - 1) q) | _ => 0w9
            in case p of
                B.Bot => 0w2 | B.In (s, t) => mix (mix (0w3, term s), term t) | B.Eq (s, t) => mix (mix (0w13, term s), term t)
              | B.Imp (a, b) => mix (mix (0w19, outline (n - 1) a), outline (n - 1) b) | B.All a => mix (0w23, outline (n - 1) a) | B.Meta (m, _) => hash_string m end
      (* the theorems that a proof refers to, each once. A part without assumptions is looked at once *)
      fun references a =
        let
          (* a part and a theorem can have the same statement: then the theorem is still a reference *)
          val (parts, theorems) : B.form list array * B.form list array = (Array.array (1009, []), Array.array (1009, []))
          fun go (D.Seq (hs, p, t, _)) found =
            let
              fun inside () =
                case t of
                  D.Hyp => found | D.Th _ => p :: found
                | D.Ap (a, b) => go a (go b found) | D.Lam (_, a) => go a found | D.Gen (_, a) => go a found
              fun place () = Word.toInt (Word.mod (outline 8 p, 0w1009))
            in
              if not (List.null hs) then inside () else
              let val (i, seen) = (place (), case t of D.Th _ => theorems | _ => parts) in
                if List.exists (fn q => q = p) (Array.sub (seen, i)) then found
                else (Array.update (seen, i, p :: Array.sub (seen, i)); inside ()) end
            end
        in go a [] end
      (* first the theorems that p refers to, each as a proof of its own *)
      fun make p =
        case result p of
          SOME th => th
        | NONE =>
            let
              val _ = case origin p of
                  SOME (D.Proved a) => List.app (fn q => if has_meta q orelse not (Option.isSome (origin q)) then () else ignore (make q)) (references a)
                | _ => ()
              val th = theorem (reference [] p)
            in (Array.update (results, slot p, (p, th) :: Array.sub (results, slot p)); forget (); th) end
    in (enter_new_origins (); make (BasePedestal.concl th)) end
end;

structure Translator = TranslatorTo (
  open Kernel
  fun stage00 th = th
  val with_assumptions = NONE
  val prefix = "");
