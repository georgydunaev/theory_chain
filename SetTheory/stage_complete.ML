(* theory_chain/SetTheory/stage_complete.ML: the rules of stage_checkers.ML prove each theorem of the stage, proved in Stage04. Load
   after complete.ML and stage_checkers.ML. Untrusted: each step is made by S.

   This is the converse of stage_checkers.ML. Together with complete.ML: for each theorem of a stage there is a list of steps that
   the checker accepts, and the theorem is in its result. The proof goes by induction over each definition of the stage: if (i, p) is
   in "not free", then the rules prove the fact (1, (i, p)), and so on. *)
functor StageComplete (structure Before : STAGE03 structure S : STAGE04 where type stage03 = Before.theorem
                       val definitions : Kernel.theorem list
                       val stage : int) =                  (* 0, 1, 2, 3 or 4 *)
struct
  structure Setting = StageSetting (structure Before = Before structure S = S val definitions = definitions val stage = stage)
  open Terms S Setting.M.H.Tools.Rules Setting.M Names Setting.M.H CodeNames QuantifierNames SequentNames ReplacementNames LeibnizNames ExpressionNames AxiomNames ProgramNames ProofNames CheckerNames Setting

  fun proved_fact n t = In (Ordered (number n, t), facts)
  fun number_set n = is (Set (number n)) (C.number_set n)

  (* ---- the rules, as laws for the variables of the definitions: a variable of Stage04 is a set i in u, not letter i ---- *)
  fun letters_in pattern =
    case pattern of C (1, X x) => [x] | C (_, a) => letters_in a | D (a, b) => letters_in a @ letters_in b | _ => []
  fun change f pattern =
    case pattern of
      C (1, X x) => f x | C (n, a) => C (n, change f a) | D (a, b) => D (change f a, change f b) | _ => pattern
  fun sets_in pattern =
    case pattern of
      C (0, _) => [code_set 0 []] | C (5, _) => [code_set 5 []] | C (1, X x) => [code_set 1 [v x]]
    | C (n, D (a, b)) => code_set n [code a, code b] :: sets_in a @ sets_in b | _ => []
  (* for all values of the variables of the rule: each is a set, or a letter; if they are different where the rule says so, and the
     premises are facts, then the result is a fact *)
  fun rule_law r =
    let
      val {variables, different, premises, result} : rule = List.nth (rules, r)
      val letters = List.concat (List.map letters_in (result :: premises @ List.concat (List.map (fn (a, b) => [a, b]) different)))
      fun is_letter_here x = List.exists (fn y => y = x) letters
      fun inside x = if is_letter_here x then "m." ^ x else x
      val named = change (fn x => C (1, X (inside x)))
      val plain = change X
      fun differ change (a, b) = Not (Equal (code (change a), code (change b)))
      fun fact_of change a =                               (* the kinds of expressions are codes too, as the letters *)
        let val (n, parts) = fact_parts a in proved_fact n (tuple (List.map (code o change) parts)) end
      fun statement_of change = chain (List.map (differ change) different @ List.map (fact_of change) premises) (fact_of change result)
      val sets = List.map (fn x => assume (Set (v (inside x)))) variables
      val (n, parts) = fact_parts result
      val ts = List.map (code o named) parts
      val result_set = by (pair_set (number n, tuple ts) :: number_set n :: tuple_sets ts @ List.concat (List.map (sets_in o named) parts) @ sets)
        (Set (Ordered (number n, tuple ts)))
      val raw = values (List.nth (#closed system, r)) (List.map (v o inside) variables)
      val side = List.foldr And (Not False) (List.map (Set o v o inside) variables @ List.map (differ named) different)
      val raw = is (chain (side :: List.map (fact_of named) premises @ [Set (Ordered (number n, tuple ts))]) (fact_of named result)) raw
      val th = by (raw :: result_set :: sets) (statement_of named)
      val equal = List.map (fn x => assume (Equal (v x, Letter (v (inside x))))) (List.filter is_letter_here variables)
      val th = if List.null equal then th else Q.replace (List.map Q.symmetric equal) th (statement_of plain)
      fun one (x, th) =
        if is_letter_here x then
          let
            val m = inside x
            val h = In (v x, u)
            val some = use (assume h) (values (assume only_letters) [v x])
            val th = take m some (fn h => use (and_left h) (use (and_right h) (discharge (Equal (v x, Letter (v m))) (discharge_set m th))))
          in discharge h th end
        else discharge (Set (v x)) th
      and discharge_set m th = discharge (Set (v m)) th
    in close variables (List.foldr one th variables) end

  (* ---- what is known about a relation: if ts is in it, then this is a fact ---- *)
  type known_facts = (int * (term list -> theorem)) list
  fun to_facts (table : known_facts) pattern =
    let
      val (n, parts) = fact_parts (change X pattern)
      val ts = List.map code parts
    in (case List.find (fn (m, _) => m = n) table of SOME (_, law) => [(ts, law)] | NONE => []) end
  fun a_set stage04 t = List.map (fn c => set_from c t) (if stage04 then [u, f4, ls4, old] else [f, ls, w])
  (* the rule r for the terms at x for its variables x, and what makes its premises true *)
  fun ready table at r =
    let
      val {variables, different, premises, ...} = List.nth (rules, r)
      val stage04 = r >= List.length R.stage03_rules
      val here = List.map at variables
      fun put t = List.foldl (fn (x, t) => substitute_in_term (at x, x, t)) t variables
      val law = values (rule_law r) here
      val premise_laws = List.concat (List.map (fn a => List.map (fn (ts, law) => law (List.map put ts)) (to_facts table a)) premises)
      fun flip (a, b) = let val (a, b) = (put (code (change X a)), put (code (change X b))) in turned (b, a) end
    in law :: premise_laws @ List.map flip different @ List.concat (List.map (a_set stage04) here) @
       (if stage04 then List.map (fn t => values f4_law [t]) here else []) end

  (* the rules for the clause c of a definition, each with the terms for the variables of the clause *)
  fun rules_for (d : I.definition) c =
    List.mapPartial (fn (r, _) =>
        case List.nth (by_clauses, r) of
          SOME (d', c', ts) => if c' = c andalso #class d' = #class d then SOME (r, ts) else NONE | NONE => NONE)
      (ListPair.zip (List.tabulate (List.length rules, fn r => r), rules))
  (* the values of the variables of the rule, if ts are the terms for the variables xs of the clause *)
  fun at_clause xs ts x =
    let fun is_x t = t = v x orelse t = Letter (v x)
    in case List.find (fn (_, t) => is_x t) (ListPair.zipEq (xs, ts)) of SOME (y, _) => v y | NONE => v x end
  fun last (Forall (_, p)) = last p | last (Implies (_, p)) = last p | last p = p

  (* the facts n: each element of the class of d gives one. special c: another proof for the clause c *)
  fun all_facts table (n, d : I.definition, clauses : Clauses.clause list) special : known_facts =
    let
      val z = v "k.z"
      val property = ("k.z", proved_fact n z)
      fun step (c, (goal, {variables, ...})) = prove goal (fn known =>
        case special c of
          SOME proof => proof known (last goal)
        | NONE => (case rules_for d c of [(r, ts)] => by (ready table (at_clause variables ts) r @ known) (last goal) | _ => raise Fail "no rule"))
        handle Fail s => raise Fail ("all_facts: the clause " ^ Int.toString c ^ " for the fact " ^ Int.toString n ^ ": " ^ s)
      val th = #induction d property (List.map step (numbered (ListPair.zipEq (#goals d property, clauses))))
    in (n, fn ts => values th [tuple ts]) :: table end
  and numbered xs = ListPair.zip (List.tabulate (List.length xs, fn i => i), xs)
  fun none _ = NONE

  (* ---- facts about each formula in a list, by induction over the list ---- *)
  type list_classes = {f : term, ls : term, oc : term, lists : I.definition, occurring : I.definition}
  val old_lists : list_classes = {f = f, ls = ls, oc = oc, lists = lists, occurring = occurring}
  val new_lists : list_classes = {f = f4, ls = ls4, oc = oc4, lists = lists4, occurring = occurring4}
  (* the fact n: each formula y in the list z has the property body (t, y), for t in the class c. The parts of the fact
     are t and z, or z and t. The rules nil and nil + 1 are for the empty list and for cons (p, l), with the name x for t *)
  fun each_facts table ({f, ls, oc, lists, occurring} : list_classes) (n, c, t_first, body, nil_rule, x) : known_facts =
    let
      fun parts (t, z) = if t_first then [t, z] else [z, t]
      val (t, y, z) = (v "m.t", v "seq.x", v "k.z")
      fun each t z = Forall ("seq.x", Implies (In (y, f), Implies (In (Ordered (y, z), oc), body (t, y))))
      fun goal t z = Implies (each t z, proved_fact n (tuple (parts (t, z))))
      fun for_all z = Forall ("m.t", Implies (In (t, c), goal t z))
      fun at y = if y = x then t else v y
      val stage04 = nil_rule >= List.length R.stage03_rules
      fun start z proof = generalisation "m.t" (discharge (In (t, c)) (discharge (each t z) (proof [assume (In (t, c)), assume (each t z)])))
      fun empty known = start Nil (fn here => by (ready table at nil_rule @ a_set stage04 t @ here @ known) (proved_fact n (tuple (parts (t, Nil)))))
      fun longer known = start (Cons (p, l)) (fn here =>
        let
          val pl = Cons (p, l)
          val sets = code_set 6 [p, l] :: a_set stage04 p @ a_set stage04 l @ known
          val first = by (closed_by occurring 0 [p, l] :: pair_set (p, pl) :: sets) (In (Ordered (p, pl), oc))
          val at_p = by (values (List.nth (here, 1)) [p] :: first :: known) (body (t, p))
          val in_l = [assume (In (y, f)), assume (In (Ordered (y, l), oc))]
          val later = by (closed_by occurring 1 [y, p, l] :: pair_set (y, pl) :: set_from f y :: in_l @ sets) (In (Ordered (y, pl), oc))
          val rest = generalisation "seq.x" (given (List.map statement in_l) (by (values (List.nth (here, 1)) [y] :: later :: in_l) (body (t, y))))
          val shorter = by (values (by known (for_all l)) [t] :: rest :: here) (proved_fact n (tuple (parts (t, l))))
        in by (ready table at (nil_rule + 1) @ shorter :: at_p :: here @ known) (proved_fact n (tuple (parts (t, pl)))) end)
      val property = ("k.z", for_all z)
      val th = #induction lists property (ListPair.mapEq (fn (goal, proof) => prove goal proof) (#goals lists property, [empty, longer]))
      val th = close ["k.z", "m.t"] (discharge (In (z, ls)) (all_elim t (use (assume (In (z, ls))) (values th [z]))))
    in (n, fn [a, b] => values th (if t_first then [b, a] else [a, b]) | _ => raise Fail "each_facts") :: table end

  (* ---- the clauses that need more than one rule, or an equation ---- *)
  (* (j, i, (a in b), (a' in b')): there is a rule for each of the four cases: a is i or not, b is i or not *)
  fun substituted_member known goal =
    let
      val [i, j, a, b, a', b'] = List.map v ["i", "j", "a", "b", "a'", "b'"]
      fun is_i (x, x') = [Equal (x, i), Equal (x', j)]
      fun other (x, x') = [Not (Equal (x, i)), Equal (x', x)]
      fun one (r, hyps, at) =
        let
          val here = List.map assume hyps
          val {result, ...} = List.nth (rules, r)
          val (n, parts) = fact_parts result
          fun put t = List.foldl (fn (x, t) => substitute_in_term (at x, x, t)) t ["a", "b"]
          val th = by (ready [] at r @ here @ known) (proved_fact n (tuple (List.map (put o code) parts)))
          val equal = List.mapPartial (fn h => case statement h of p => if List.exists (fn q => q = p) (is_i (a, a') @ is_i (b, b') @ [Equal (a', a), Equal (b', b)])
            then SOME (Q.symmetric h) else NONE) here
        in given hyps (Q.replace equal th goal) end
    in by (List.map one [(15, is_i (a, a') @ is_i (b, b'), v), (16, is_i (a, a') @ other (b, b'), v), (17, other (a, a') @ is_i (b, b'), v),
         (18, other (a, a') @ other (b, b'), v)] @ known) goal end
  (* the law of class terms, whose parts have names in the definition *)
  fun class_law table r known goal =
    let
      val [a, b, c, k] = List.map v ["a", "b", "c", "k"]
      val equations = class_law_parts (k, i, p) (a, b, c)
      val [e_a, e_b, e_c] = List.map (by known) equations
      val (in_class, is_a_set) = (Member (i, Abstract (i, p)), IsSet k i)
      val e_c = Q.replace [e_b] e_c (Equal (c, Conj (is_a_set, p)))
      val th = by (ready table v r @ known) (proved_fact proved_number (Ordered (l, LeibnizNames.Both (in_class, Conj (is_a_set, p)))))
    in Q.replace [Q.symmetric e_a, Q.symmetric e_c] th goal end

  (* ---- all definitions of the stage, each after those that it uses ---- *)
  val table = all_facts [] (0, M.formulas, formula_clauses w) none
  val table = all_facts table (1, not_free, not_free_clauses (w, f)) none
  val table = all_facts table (2, free_for_class, free_for_clauses (w, f, nf)) none
  val table = all_facts table (3, substitution, substitution_clauses (w, f)) (fn 1 => SOME substituted_member | _ => NONE)
  val table = if stage = 0 then table else all_facts table (4, lists, list_clauses f) none
  val table = if stage = 0 then table else all_facts table (5, occurring, occurs_clauses (f, ls)) none
  val table = if stage = 0 then table else each_facts table old_lists (6, w, true, fn (t, y) => In (Ordered (t, y), nf), 26, "i")
  val table = if stage = 0 then table else each_facts table old_lists (7, ls, false, fn (t, y) => In (Ordered (y, t), oc), 28, "m")
  val table = all_facts table (9, axioms, set_axiom_clauses (w, f, nf)) none
  val table = if stage < 2 then table else all_facts table (10, relation, replaced_clauses (w, f, nf) (ls, oc)) none
  val table = if stage < 3 then table else all_facts table (11, exchanged, exchanged_clauses (w, f)) none
  val table = if stage = 0 then all_facts table (21, theorems0, clauses0) none else all_facts table (8, sequents, proof_clauses) none

  (* Stage04: the list l of a theorem (l, x) is a list. So the rules for "in all formulas of l" can be used *)
  val shorter_list =
    let
      val [p', l'] = List.map v ["p'", "l'"]
      val pl = Cons (p, l)
      val hyps = [Set p, Set l, In (pl, ls4)]
      val sets = code_set 6 [p, l] :: code_set 6 [p', l'] :: set_from f4 p' :: set_from ls4 l' :: List.map assume hyps
      val th = I.by_cases lists4 (list_clauses f4) pl (In (l, ls4)) (fn n => fn h =>
        if n = 0 then by (h :: codes_law "nil and cons" [p, l] :: turned (pl, Nil) :: sets) (In (l, ls4))
        else let val parts = by (h :: codes_law "cons" [p, l, p', l'] :: sets) (And (Equal (p, p'), Equal (l, l')))
             in Q.replace [Q.symmetric (and_right parts)] (by (h :: sets) (In (l', ls4))) (In (l, ls4)) end)
    in close ["p", "l"] (given hyps (use (assume (List.last hyps)) th)) end
  fun list_of_theorem () =
    let
      fun body ts = case ts of [l, _] => In (l, ls4) | _ => raise Fail "list_of_theorem"
      fun step n known =
        let
          val pl = Cons (p, l)
          val (a, c) = (v "a", v "c")
          val [(r, _)] = rules_for theorems4 n
          val (_, [_, result]) = fact_parts (change X (#result (List.nth (rules, r))))
          val (ac, ca) = (To (a, c), To (c, a))
          (* the class of terms and its law: see class_law *)
          val (x, sets) = if n <> 6 then (code result, sets_in result) else
            (LeibnizNames.Both (a, c), [code_set 0 [], code_set 2 [a, c], code_set 2 [c, a], code_set 2 [ca, Bottom], code_set 2 [ac, Negation ca],
              code_set 2 [To (ac, Negation ca), Bottom]])
          fun premise (l', x) = from_tuple body [l', x] (code_set 6 [p, l] :: known)
          val t = if n = 11 then v "m" else l
          val th = case n of
              8 => premise (l, p) | 9 => premise (l, p)
            | 10 => by (premise (pl, q) :: values shorter_list [p, l] :: known) (In (l, ls4)) | _ => by known (In (t, ls4))
        in to_tuple body [t, x] (set_from ls4 t :: sets @ known) th end
    in over_tuples [l, x] theorems4 body (List.tabulate (List.length clauses4, step)) end
  (* the axiom (all i p) -> q, if q is p[a/i]: i is a variable, since it is one in each clause of the definition of p[a/i] *)
  fun variable_put () =
    let
      fun body ts = case ts of [_, i, _, _, _] => In (i, u) | _ => raise Fail "variable_put"
      fun step n known =
        let
          val [(r, _)] = rules_for put n
          val (_, parts) = fact_parts (change X (#result (List.nth (rules, r))))
          fun at t = substitute_in_term (v "s", "t", t)    (* the rule has the name t for the term s of the definition *)
        in to_tuple body (List.map (at o code) parts) (code_set 0 [] :: code_set 5 [] :: List.concat (List.map sets_in parts) @ known)
             (by known (In (i, u))) end
    in over_tuples (List.map v ["s", "i", "k", "x", "y"]) put body (List.tabulate (6, step)) end
  fun put_axiom variables_of table known goal =
    let
      fun body ts = case ts of [_, i, _, _, _] => In (i, u) | _ => raise Fail "put_axiom"
      val ts = [v "a", i, F, p, q]
    in by (from_tuple body ts (code_set 0 [] :: values variables_of [tuple ts] :: known) :: ready table v 93 @ known) goal end
  (* the clause n of Stage04, whose rule is r, if it needs that l is a list *)
  fun with_list lists_of table r known goal =
    let
      fun body ts = case ts of [l, _] => In (l, ls4) | _ => raise Fail "with_list"
      (* the premise: (l, p), or for the rule 99 (cons (p, l), q) *)
      val ts = if r = 99 then [Cons (p, l), q] else [l, p]
    in by (from_tuple body ts (code_set 6 [p, l] :: values lists_of [tuple ts] :: known) :: values shorter_list [p, l] :: ready table v r @ known) goal end

  val table = if stage < 4 then table else
    let
      val table = all_facts table (12, old_formulas, formula_clauses u) none
      val table = all_facts table (13, expressions, expression_clauses u) none
      val table = all_facts table (14, absent, absent_clauses (u, ex)) none
      val table = all_facts table (15, put, put_clauses (u, ex, nx)) none
      val table = all_facts table (16, lists4, list_clauses f4) none
      val table = all_facts table (17, occurring4, occurs_clauses (f4, ls4)) none
      val table = each_facts table new_lists (18, u, true, fn (t, y) => In (Triple (t, F, y), nx), 85, "i")
      val table = each_facts table new_lists (19, ls4, false, fn (t, y) => In (Ordered (y, t), oc4), 87, "m")
      val lists_of = list_of_theorem ()
      fun special n = case n of
          4 => SOME (put_axiom (variable_put ()) table) | 6 => SOME (class_law table 95) | 9 => SOME (with_list lists_of table 98) | 10 => SOME (with_list lists_of table 99)
        | 11 => SOME (with_list lists_of table 100) | _ => NONE
    in all_facts table (20, theorems4, clauses4) special end

  (* z: if z is in the class of the theorems (l, x) of the stage, then the rules prove the fact (8, z), in Stage04 (20, z), in Stage00 (21, z) *)
  val rules_are_complete =
    let
      val z = v "k.z"
      val SOME (_, law) = List.find (fn (n, _) => n = proved_number) table
      val th = generalisation "k.z" (law [z])
      val th = with_class (Setting.M.meaning ("k.facts", Clauses.Least clauses, clauses)) th
    in with_definitions (only_letters, letters_are_letters) th end

  (* z: if z is a theorem (l, x) of the stage, in Stage00 a theorem x, then the checker for its rules accepts a proof of it: for some steps m.s, it gives a
     list m.y in which this fact occurs. law is what CompleteChecker.complete_law says about these rules *)
  fun accepts law =
    let
      val z = v "k.z"
      val th = values rules_are_complete [z]
      val provable = case statement th of Implies (h, _) => h | _ => raise Fail "accepts"
    in close ["k.z"] (discharge provable (use (use (assume provable) th) (values law [Ordered (number proved_number, z)]))) end
end;
