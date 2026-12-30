(* theory_chain/SetTheory/stage_checkers.ML: the rules of the stages for the checker, proved in Stage04. Load after checker.ML
   and axioms.ML. Untrusted: each step is made by S. This is the last part of 4.2 in ../STEPS.txt.

   The definition of Stage01 in natural.ML has relations as "not free" beside its rules. Here all are rules of one system: a pair of
   a number and x says that x is a formula, or that it is (i, p) and i is not free in p, and so on. So a proof for the checker has
   steps for these facts too. What it proves about sequents is a theorem of the stage. The variables of formulas are any sets, since
   a program can not ask if something is in a class. But in Stage04 a variable must not be the code of a class term. So there the
   variables are the codes of letters. *)
structure StageRules =
struct
  local
    open Terms Names CodeNames QuantifierNames SequentNames CheckerNames
    fun X' x = X x
    val [i, j, k, a, b, c, p, q, r, l, m] = List.map X ["i", "j", "k", "a", "b", "c", "p", "q", "r", "l", "m"]
    val p' = X "p'" and q' = X "q'"
    fun tuple [t] = t | tuple (t :: ts) = D (t, tuple ts) | tuple [] = raise Fail "tuple"
    val none = K ProgramNames.No_parts
    val (bottom, nil_list) = (C (0, none), C (5, none))
    fun to (p, q) = C (2, D (p, q)) fun member (i, j) = C (3, D (i, j)) fun all (i, p) = C (4, D (i, p)) fun cons (p, l) = C (6, D (p, l))
    fun no p = to (p, bottom)
    fun conj (p, q) = no (to (p, no q)) fun both (p, q) = conj (to (p, q), to (q, p)) fun either (p, q) = to (no p, q)
    fun some (i, p) = no (all (i, no p)) fun is_set k i = some (k, member (i, k))
    fun same k (i, j) = all (k, both (member (k, i), member (k, j)))
    val e = X "e"
    fun says n ts = C (n, tuple ts)
    fun variables_in pattern found =
      case pattern of
        X x => if List.exists (fn y => y = x) found then found else found @ [x]
      | K _ => found | D (a, b) => variables_in b (variables_in a found) | C (_, a) => variables_in a found
    fun rule different premises result : rule =
      {variables = List.foldl (fn (a, xs) => variables_in a xs) [] (result :: premises), different = different, premises = premises, result = result}
  in
    (* the numbers of the facts, and how many parts each has: p is a formula; (i, p): i is not free in p; (j, i, p): j is free for i
       in p; (j, i, p, q): q is p[j/i]; l is a list of formulas; (p, l): p occurs in l; (i, l): i is free in no formula of l;
       (l, m): what occurs in l occurs in m; (l, p): p is provable from l; p is an axiom of set
       theory, as in axioms.ML; (l, a, b, x, y): y is x with some a replaced by b, as in replacement.ML; (i, j, x, y): y is x with some i replaced by j, as in leibniz.ML *)
    val (formula, not_free, free_for, becomes, list, occurs, free_in_none, inside, proved) = (0, 1, 2, 3, 4, 5, 6, 7, 8)
    val (axiom, replaced, exchanged) = (9, 10, 11)
    val stage01_rules : rule list =
      [rule [] [] (says formula [bottom]),
       rule [] [] (says formula [member (i, j)]),
       rule [] [says formula [p], says formula [q]] (says formula [to (p, q)]),
       rule [] [says formula [p]] (says formula [all (i, p)]),

       rule [] [] (says not_free [i, bottom]),
       rule [(j, i), (k, i)] [] (says not_free [i, member (j, k)]),
       rule [] [says not_free [i, p], says not_free [i, q]] (says not_free [i, to (p, q)]),
       rule [] [says formula [p]] (says not_free [i, all (i, p)]),
       rule [] [says not_free [i, p]] (says not_free [i, all (j, p)]),

       rule [] [] (says free_for [j, i, bottom]),
       rule [] [] (says free_for [j, i, member (a, b)]),
       rule [] [says free_for [j, i, p], says free_for [j, i, q]] (says free_for [j, i, to (p, q)]),
       rule [] [says not_free [i, all (k, p)], says formula [p]] (says free_for [j, i, all (k, p)]),
       rule [(k, j)] [says free_for [j, i, p]] (says free_for [j, i, all (k, p)]),

       rule [] [] (says becomes [j, i, bottom, bottom]),
       rule [] [] (says becomes [j, i, member (i, i), member (j, j)]),
       rule [(b, i)] [] (says becomes [j, i, member (i, b), member (j, b)]),
       rule [(a, i)] [] (says becomes [j, i, member (a, i), member (a, j)]),
       rule [(a, i), (b, i)] [] (says becomes [j, i, member (a, b), member (a, b)]),
       rule [] [says becomes [j, i, p, p'], says becomes [j, i, q, q']] (says becomes [j, i, to (p, q), to (p', q')]),
       rule [] [says formula [p]] (says becomes [j, i, all (i, p), all (i, p)]),
       rule [(k, i)] [says becomes [j, i, p, p']] (says becomes [j, i, all (k, p), all (k, p')]),

       rule [] [] (says list [nil_list]),
       rule [] [says formula [p], says list [l]] (says list [cons (p, l)]),
       rule [] [says formula [p], says list [l]] (says occurs [p, cons (p, l)]),
       rule [] [says occurs [p, l], says formula [q]] (says occurs [p, cons (q, l)]),
       rule [] [] (says free_in_none [i, nil_list]),
       rule [] [says not_free [i, p], says free_in_none [i, l]] (says free_in_none [i, cons (p, l)]),
       rule [] [says list [m]] (says inside [nil_list, m]),
       rule [] [says occurs [p, m], says inside [l, m]] (says inside [cons (p, l), m]),

       rule [] [says list [l], says formula [p], says formula [q]] (says proved [l, to (p, to (q, p))]),
       rule [] [says list [l], says formula [p], says formula [q], says formula [r]]
         (says proved [l, to (to (p, to (q, r)), to (to (p, q), to (p, r)))]),
       rule [] [says list [l], says formula [p]] (says proved [l, to (no (no p), p)]),
       rule [] [says list [l], says free_for [j, i, p], says becomes [j, i, p, q]] (says proved [l, to (all (i, p), q)]),
       rule [] [says list [l], says not_free [i, p], says formula [q]] (says proved [l, to (all (i, to (p, q)), to (p, all (i, q)))]),
       rule [] [says occurs [p, l]] (says proved [l, p]),
       rule [] [says proved [l, p], says proved [l, to (p, q)], says formula [q]] (says proved [l, q]),
       rule [] [says free_in_none [i, l], says proved [l, p]] (says proved [l, all (i, p)]),
       rule [] [says proved [cons (p, l), q], says formula [p], says list [l]] (says proved [l, to (p, q)]),
       rule [] [says inside [l, m], says proved [l, p]] (says proved [m, p]),

       rule [] [says list [l], says axiom [p]] (says proved [l, p]),
       rule [(a, b), (a, c), (b, c), (k, a), (k, b)] [] (says axiom [all (a, all (b, to (same k (a, b), all (c, to (member (a, c), member (b, c))))))]),
       rule [(a, i), (k, i)] [says formula [p], says not_free [a, p]] (says axiom [some (a, all (i, both (member (i, a), conj (is_set k i, p))))]),
       rule [(a, b), (a, c), (b, c), (i, a), (i, b), (i, c), (k, a), (k, b), (k, c), (k, i)] []
         (says axiom [all (a, all (b, to (is_set k a, to (is_set k b,
           some (c, conj (is_set k c, all (i, both (member (i, c), either (same k (i, a), same k (i, b))))))))))]),
       rule [(e, i), (k, e)] [] (says axiom [some (e, conj (is_set k e, all (i, no (member (i, e)))))])]
    (* Stage00. The first 22 rules, about formulas, free variables and substitution, are those of Stage01. A theorem of Stage00 has no
       assumptions, so there are no lists: the fact "p is a theorem" has the number 21, which no fact of the other stages has *)
    val theorem = 21
    fun is_theorem p = says theorem [p]
    val stage00_rules = List.take (stage01_rules, 22) @
      [rule [] [says formula [p], says formula [q]] (is_theorem (to (p, to (q, p)))),
       rule [] [says formula [p], says formula [q], says formula [r]] (is_theorem (to (to (p, to (q, r)), to (to (p, q), to (p, r))))),
       rule [] [says formula [p]] (is_theorem (to (no (no p), p))),
       rule [] [says free_for [j, i, p], says becomes [j, i, p, q]] (is_theorem (to (all (i, p), q))),
       rule [] [says not_free [i, p], says formula [q]] (is_theorem (to (all (i, to (p, q)), to (p, all (i, q))))),
       rule [] [is_theorem p, is_theorem (to (p, q)), says formula [q]] (is_theorem q),
       rule [] [is_theorem p] (is_theorem (all (i, p))),
       rule [] [says axiom [p]] (is_theorem p)] @
      List.drop (stage01_rules, 41)
    val stage02_rules = stage01_rules @
      [rule [] [says list [l], says formula [a], says formula [b], says formula [p]] (says replaced [l, a, b, p, p]),
       rule [] [says list [l], says formula [a], says formula [b]] (says replaced [l, a, b, a, b]),
       rule [] [says replaced [l, a, b, p, p'], says replaced [l, a, b, q, q']] (says replaced [l, a, b, to (p, q), to (p', q')]),
       rule [] [says replaced [l, a, b, p, p'], says free_in_none [i, l]] (says replaced [l, a, b, all (i, p), all (i, p')]),
       rule [] [says replaced [l, a, b, p, p'], says proved [l, to (a, b)], says proved [l, to (b, a)]] (says proved [l, to (p, p')])]
    val stage03_rules = stage02_rules @
      [rule [] [says formula [p]] (says exchanged [i, j, p, p]),
       rule [] [] (says exchanged [i, j, member (i, c), member (j, c)]),
       rule [] [] (says exchanged [i, j, member (c, i), member (c, j)]),
       rule [] [] (says exchanged [i, j, member (i, i), member (j, j)]),
       rule [] [says exchanged [i, j, p, p'], says exchanged [i, j, q, q']] (says exchanged [i, j, to (p, q), to (p', q')]),
       rule [(c, i), (c, j)] [says exchanged [i, j, p, p']] (says exchanged [i, j, all (c, p), all (c, p')]),
       rule [(k, i), (k, j)] [says list [l], says exchanged [i, j, p, p']] (says proved [l, to (same k (i, j), to (p, p'))])]
    (* Stage04. The kind of an expression is fo, a formula, or te, a term. p is a formula without class terms; (k, x): x is an
       expression of the kind k; (i, k, x): the variable i is not free in the expression x of the kind k; (a, i, k, x, y): y is x[a/i].
       Then the facts 4 to 8 once more, for formulas with class terms *)
    val (old, expression, absent, put, list4, occurs4, absent_in_all, inside4, proved4) = (12, 13, 14, 15, 16, 17, 18, 19, 20)
    val (fo, te) = (bottom, nil_list)
    fun letter x = C (1, x)
    val (i', j', k') = (letter i, letter j, letter k)
    val (t, a', b') = (X "t", X "a'", X "b'")
    fun class (i, p) = C (7, D (i, p))
    val term_t = says expression [te, t]
    val stage04_rules = stage03_rules @
      [rule [] [] (says old [bottom]),
       rule [] [] (says old [member (i', j')]),
       rule [] [says old [p], says old [q]] (says old [to (p, q)]),
       rule [] [says old [p]] (says old [all (i', p)]),

       rule [] [] (says expression [fo, bottom]),
       rule [] [says expression [te, a], says expression [te, b]] (says expression [fo, member (a, b)]),
       rule [] [says expression [fo, p], says expression [fo, q]] (says expression [fo, to (p, q)]),
       rule [] [says expression [fo, p]] (says expression [fo, all (i', p)]),
       rule [] [] (says expression [te, i']),
       rule [] [says expression [fo, p]] (says expression [te, class (i', p)]),

       rule [] [] (says absent [i', fo, bottom]),
       rule [] [says absent [i', te, a], says absent [i', te, b]] (says absent [i', fo, member (a, b)]),
       rule [] [says absent [i', fo, p], says absent [i', fo, q]] (says absent [i', fo, to (p, q)]),
       rule [] [says expression [fo, p]] (says absent [i', fo, all (i', p)]),
       rule [] [says absent [i', fo, p]] (says absent [i', fo, all (j', p)]),
       rule [(j', i')] [] (says absent [i', te, j']),
       rule [] [says expression [fo, p]] (says absent [i', te, class (i', p)]),
       rule [] [says absent [i', fo, p]] (says absent [i', te, class (j', p)]),

       rule [] [term_t, says absent [i', k, p]] (says put [t, i', k, p, p]),
       rule [] [term_t] (says put [t, i', te, i', t]),
       rule [] [term_t, says put [t, i', te, a, a'], says put [t, i', te, b, b']] (says put [t, i', fo, member (a, b), member (a', b')]),
       rule [] [term_t, says put [t, i', fo, p, p'], says put [t, i', fo, q, q']] (says put [t, i', fo, to (p, q), to (p', q')]),
       rule [(j', i')] [term_t, says absent [j', te, t], says put [t, i', fo, p, p']] (says put [t, i', fo, all (j', p), all (j', p')]),
       rule [(j', i')] [term_t, says absent [j', te, t], says put [t, i', fo, p, p']] (says put [t, i', te, class (j', p), class (j', p')]),

       rule [] [] (says list4 [nil_list]),
       rule [] [says expression [fo, p], says list4 [l]] (says list4 [cons (p, l)]),
       rule [] [says expression [fo, p], says list4 [l]] (says occurs4 [p, cons (p, l)]),
       rule [] [says occurs4 [p, l], says expression [fo, q]] (says occurs4 [p, cons (q, l)]),
       rule [] [] (says absent_in_all [i', nil_list]),
       rule [] [says expression [fo, p], says absent [i', fo, p], says absent_in_all [i', l]] (says absent_in_all [i', cons (p, l)]),
       rule [] [says list4 [m]] (says inside4 [nil_list, m]),
       rule [] [says occurs4 [p, m], says inside4 [l, m]] (says inside4 [cons (p, l), m]),

       rule [] [says list4 [l], says old [p], says proved [nil_list, p]] (says proved4 [l, p]),
       rule [] [says list4 [l], says expression [fo, p], says expression [fo, q]] (says proved4 [l, to (p, to (q, p))]),
       rule [] [says list4 [l], says expression [fo, p], says expression [fo, q], says expression [fo, r]]
         (says proved4 [l, to (to (p, to (q, r)), to (to (p, q), to (p, r)))]),
       rule [] [says list4 [l], says expression [fo, p]] (says proved4 [l, to (no (no p), p)]),
       rule [] [says list4 [l], says put [a, i', fo, p, q]] (says proved4 [l, to (all (i', p), q)]),
       rule [] [says list4 [l], says expression [fo, q], says absent [i', fo, p]] (says proved4 [l, to (all (i', to (p, q)), to (p, all (i', q)))]),
       rule [(k', i')] [says list4 [l], says expression [fo, p]]
         (says proved4 [l, both (member (i', class (i', p)), conj (is_set k' i', p))]),
       rule [] [says occurs4 [p, l]] (says proved4 [l, p]),
       rule [] [says proved4 [l, p], says proved4 [l, to (p, q)]] (says proved4 [l, q]),
       rule [] [says absent_in_all [i', l], says proved4 [l, p]] (says proved4 [l, all (i', p)]),
       rule [] [says proved4 [cons (p, l), q], says expression [fo, p], says list4 [l]] (says proved4 [l, to (p, q)]),
       rule [] [says inside4 [l, m], says proved4 [l, p]] (says proved4 [m, p])]
    val all_rules = [stage01_rules, stage02_rules, stage03_rules, stage04_rules]
    fun rules_of stage = if stage = 0 then stage00_rules else List.nth (all_rules, stage - 1)
  end
  (* the variables of Stage04: the codes (letter i) for all sets i *)
  local open Terms Names CodeNames
  in val Letters = Class ("x", Exists ("i", And (Set (Variable "i"), Equal (Variable "x", Letter (Variable "i"))))) end
end;

functor StageSetting (structure Before : STAGE03 structure S : STAGE04 where type stage03 = Before.theorem
                      val definitions : Kernel.theorem list
                      val stage : int) =                   (* 0, 1, 2, 3 or 4 *)
struct
  structure M = Natural (structure Before = Before structure S = S val definitions = definitions)
  open Terms S M.H.Tools.Rules M Names M.H CodeNames QuantifierNames SequentNames ReplacementNames LeibnizNames ExpressionNames AxiomNames ProgramNames ProofNames CheckerNames
  structure R = StageRules
  val facts = v "k.facts"
  val rules = R.rules_of stage
  val clauses = List.map rule_clause rules
  val system = I.assumed facts clauses
  val (re, le) = (v "re", v "le")
  (* sq: what is provable in the stage. The clauses of a stage are those of the stage before, and more *)
  val (proof_class, proof_clauses) = case Int.max (1, Int.min (stage, 3)) of   (* Stage00 uses no sequents *)
      1 => (Sequents base (ls, oc, s), sequent_clauses base (ls, oc, s))
    | 2 => (Stage02Proofs base (ls, oc, re, s), stage02_clauses base (ls, oc, re, s))
    | 3 => (Stage03Proofs base (ls, oc, re, le, s), stage03_clauses base (ls, oc, re, le, s))
    | _ => raise Fail "StageChecker: no such stage"
  val sequents = I.assumed sq proof_clauses
  val relation = I.assumed re (replaced_clauses (w, f, nf) (ls, oc))
  val exchanged = I.assumed le (exchanged_clauses (w, f))
  val axioms = I.assumed s (set_axiom_clauses (w, f, nf))
  (* pr: the theorems of Stage00 *)
  val pr = v "pr"
  val clauses0 = QuantifierNames.proof_clauses base (s, w)
  val theorems0 = I.assumed pr clauses0
  (* Stage04: its formulas f4, lists of them ls4, and the theorems th4. sq is then what Stage03 proves *)
  val [u, ex, nx, sx, f4, old, ls4, oc4, th4] = List.map v ["u", "ex", "nx", "sx", "f4", "old", "ls4", "oc4", "th4"]
  val clauses4 = stage04_clauses (u, f4, nx, sx, old, ls4, oc4, sq)
  val [old_formulas, expressions, absent, put, lists4, occurring4, theorems4] = List.map (fn (c, clauses) => I.assumed c clauses)
    [(old, formula_clauses u), (ex, expression_clauses u), (nx, absent_clauses (u, ex)), (sx, put_clauses (u, ex, nx)),
     (ls4, list_clauses f4), (oc4, occurs_clauses (f4, ls4)), (th4, clauses4)]
  val f4_law = assume (Forall ("k.x", Implies (Set (v "k.x"), Iff (In (v "k.x", f4), In (Ordered (F, v "k.x"), ex)))))
  val proved_number = if stage = 4 then R.proved4 else if stage = 0 then R.theorem else R.proved
  val lists = I.assumed ls (list_clauses f)
  val occurring = I.assumed oc (occurs_clauses (f, ls))
  fun number_set n = is (Set (number n)) (C.number_set n)
  fun less (m, n) = is (Not (Equal (number m, number n))) (C.less (m, n))
  (* each set is in w *)
  val all_in_w = Forall ("k.x", Implies (Set (v "k.x"), In (v "k.x", w)))

  (* what a proof needs to know about the class u: each set is the letter of a variable in it, or: only letters are in it. Both are
     proved for the class R.Letters *)
  val x = v "k.x"
  fun is_letter y = Exists ("k.i", And (Set (v "k.i"), Equal (y, Letter (v "k.i"))))
  fun in_letters y = Q.replace [] (N.member (y, R.Letters)) (Iff (In (y, R.Letters), And (Set y, is_letter y)))
  val all_letters = Forall ("k.x", Implies (Set x, In (Letter x, u)))
  val only_letters = Forall ("k.x", Implies (In (x, u), is_letter x))
  fun sets_are_letters () =
    let val code = Letter x
        val here = witness (x, "k.i", And (Set (v "k.i"), Equal (code, Letter (v "k.i")))) (by [assume (Set x), Q.reflexive code] (And (Set x, Equal (code, code))))
    in generalisation "k.x" (discharge (Set x) (by [in_letters code, here, code_set 1 [x], assume (Set x)] (In (code, R.Letters)))) end
  fun letters_are_letters () = generalisation "k.x" (by [in_letters x] (Implies (In (x, R.Letters), is_letter x)))

  (* ---- the facts and the rules ---- *)
  (* the numbers of the facts of the stage, and how many parts each has *)
  val parts_of = if stage = 0 then [(R.formula, 1), (R.not_free, 2), (R.free_for, 3), (R.becomes, 4), (R.axiom, 1), (R.theorem, 1)] else
    let val counts = [1, 2, 3, 4, 1, 2, 2, 2, 2, 1, 5, 4, 1, 2, 3, 5, 1, 2, 2, 2, 2]
    in List.tabulate (if stage = 4 then 21 else 9 + stage, fn n => (n, List.nth (counts, n))) end
  (* the number and the parts of a fact *)
  fun fact_parts (C (n, a)) =
        let fun all 1 a = [a] | all k (D (a, b)) = a :: all (k - 1) b | all _ _ = raise Fail "fact_parts"
        in (n, all (#2 (valOf (List.find (fn (m, _) => m = n) parts_of))) a) end
    | fact_parts _ = raise Fail "fact_parts"
  (* a pattern as the code of a formula or a list, with the names of codes.ML. value has the same term, with other bound names *)
  fun code pattern =
    case pattern of
      X x => v x | C (0, _) => Bottom | C (1, a) => Letter (code a) | C (7, D (a, b)) => Abstract (code a, code b) | C (2, D (a, b)) => To (code a, code b) | C (3, D (a, b)) => Member (code a, code b)
    | C (4, D (a, b)) => All (code a, code b) | C (5, _) => Nil | C (6, D (a, b)) => Cons (code a, code b) | _ => raise Fail "code"
  (* laws for each code in a pattern: it is a set, and it is a formula, if its parts are *)
  fun code_laws pattern =
    case pattern of
      X _ => []
    | C (0, _) => [code_set 0 [], closed_by M.formulas 0 []]
    | C (5, _) => [code_set 5 [], closed_by lists 0 []]
    | C (1, a) => code_set 1 [code a] :: code_laws a
    | C (n, D (a, b)) =>
        let val ts = [code a, code b]
        in code_set n ts :: code_laws a @ code_laws b @
           (case n of 2 => [closed_by M.formulas 2 ts] | 3 => [closed_by M.formulas 1 ts] | 4 => [closed_by M.formulas 3 ts] | 6 => [closed_by lists 1 ts] | _ => []) end
    | _ => raise Fail "code_laws"
  (* the clauses of the definitions in quantifiers.ML and natural.ML for the rules, except those for each formula in a list *)
  val by_clauses =
    let
      val [i, j, k, a, b, c, p', q'] = List.map v ["i", "j", "k", "a", "b", "c", "p'", "q'"]
      val e = v "e" fun ax_ n ts = SOME (axioms, n, ts)
      fun fo_ n ts = SOME (M.formulas, n, ts)
      fun nf_ n ts = SOME (not_free, n, ts) fun ff_ n ts = SOME (free_for_class, n, ts) fun su_ n ts = SOME (substitution, n, ts)
      fun ls_ n ts = SOME (lists, n, ts) fun oc_ n ts = SOME (occurring, n, ts) fun sq_ n ts = SOME (sequents, n, ts)
      fun re_ n ts = SOME (relation, n, [l, a, b] @ ts) fun le_ n ts = SOME (exchanged, n, [i, j] @ ts)
    in [fo_ 0 [], fo_ 1 [i, j], fo_ 2 [p, q], fo_ 3 [i, p],
        nf_ 0 [i], nf_ 1 [i, j, k], nf_ 2 [i, p, q], nf_ 3 [i, p], nf_ 4 [i, j, p],
        ff_ 0 [j, i], ff_ 1 [j, i, a, b], ff_ 2 [j, i, p, q], ff_ 3 [j, i, k, p], ff_ 4 [j, i, k, p],
        su_ 0 [j, i], su_ 1 [j, i, i, i, j, j], su_ 1 [j, i, i, b, j, b], su_ 1 [j, i, a, i, a, j], su_ 1 [j, i, a, b, a, b],
        su_ 2 [j, i, p, q, p', q'], su_ 3 [j, i, p], su_ 4 [j, i, k, p, p'],
        ls_ 0 [], ls_ 1 [p, l], oc_ 0 [p, l], oc_ 1 [p, q, l], NONE, NONE, NONE, NONE,
        sq_ 1 [l, p, q], sq_ 2 [l, p, q, r], sq_ 3 [l, p], sq_ 4 [l, i, j, p, q], sq_ 5 [l, i, p, q], sq_ 6 [l, p], sq_ 7 [l, p, q],
        sq_ 8 [l, i, p], sq_ 9 [l, p, q], sq_ 10 [l, m, p],
        sq_ 0 [l, p], ax_ 0 [a, b, c, k], ax_ 1 [a, i, k, p], ax_ 2 [a, b, c, i, k], ax_ 3 [e, i, k],
        re_ 0 [p], re_ 1 [], re_ 2 [p, q, p', q'], re_ 3 [i, p, p'], sq_ 11 [l, a, b, p, p'],
        le_ 0 [p], le_ 1 [c], le_ 2 [c], le_ 3 [], le_ 4 [p, q, p', q'], le_ 5 [c, p, p'], sq_ 12 [l, i, j, k, p, p']] @
      let
        val [t, a', b'] = List.map v ["t", "a'", "b'"]
        val (i, j, k') = (Letter i, Letter j, Letter k)
        val (c1, c2) = (Member (i, Abstract (i, p)), IsSet k' i)
        fun old_ n ts = SOME (old_formulas, n, ts) fun ex_ n ts = SOME (expressions, n, ts) fun nx_ n ts = SOME (absent, n, i :: ts)
        fun sx_ n ts = SOME (put, n, [t, i] @ ts) fun ls_ n ts = SOME (lists4, n, ts) fun oc_ n ts = SOME (occurring4, n, ts)
        fun th_ n ts = SOME (theorems4, n, l :: ts)
      in [old_ 0 [], old_ 1 [i, j], old_ 2 [p, q], old_ 3 [i, p],
          ex_ 0 [], ex_ 1 [a, b], ex_ 2 [p, q], ex_ 3 [i, p], ex_ 4 [i], ex_ 5 [i, p],
          nx_ 0 [], nx_ 1 [a, b], nx_ 2 [p, q], nx_ 3 [p], nx_ 4 [j, p], nx_ 5 [j], nx_ 6 [p], nx_ 7 [j, p],
          sx_ 0 [k, p], sx_ 1 [], sx_ 2 [a, b, a', b'], sx_ 3 [p, q, p', q'], sx_ 4 [j, p, p'], sx_ 5 [j, p, p'],
          ls_ 0 [], ls_ 1 [p, l], oc_ 0 [p, l], oc_ 1 [p, q, l], NONE, NONE, NONE, NONE,
          th_ 0 [p], th_ 1 [p, q], th_ 2 [p, q, r], th_ 3 [p], th_ 4 [a, i, p, q], th_ 5 [i, p, q], th_ 6 [i, k', p, c1, c2, Conj (c2, p)],
          th_ 7 [p], th_ 8 [p, q], th_ 9 [i, p], th_ 10 [p, q], th_ 11 [m, p]] end end

  val by_clauses = if stage > 0 then by_clauses else
    let fun th_ n ts = SOME (theorems0, n, ts)
        val (i, j) = (v "i", v "j")
    in List.take (by_clauses, 22) @ [th_ 1 [p, q], th_ 2 [p, q, r], th_ 3 [p], th_ 5 [i, j, p, q], th_ 6 [i, p, q], th_ 4 [p, q], th_ 7 [i, p], th_ 0 [p]] @
       List.take (List.drop (by_clauses, 41), 4) end

  (* th without the variables for the definitions of the stage: the definitions are put in, with all sets as variables of formulas.
     law_of_letters: what th assumes about u, letters: its proof for R.Letters *)
  fun with_definitions (law_of_letters, letters) th =
    let
      fun put_classes th = List.foldl (fn (m, th) => with_class m th) th o List.map M.meaning
      (* the classes of Stage04, first those whose definitions use the others *)
      val th = if stage < 4 then th else
        let
          val base4 = (u, f4, nx, sx, old, ls4, oc4, sq)
          val th = put_classes th [("th4", Stage04Proofs base4, clauses4), ("oc4", Occurs (f4, ls4), occurs_clauses (f4, ls4)),
            ("ls4", Lists f4, list_clauses f4)]
          val class = FormulasIn ex
          val in_class = In (Ordered (F, x), ex)
          val member = Q.replace [] (N.member (x, class)) (Iff (In (x, class), And (Set x, And (Set x, in_class))))
          val law = generalisation "k.x" (discharge (Set x) (by [member, assume (Set x)] (Iff (In (x, class), in_class))))
          val th = M.without [law] (values (generalisation "f4" (discharge (statement f4_law) th)) [class])
        in put_classes th [("old", QFormulas u, formula_clauses u), ("sx", PutFor (u, ex, nx), put_clauses (u, ex, nx)),
             ("nx", AbsentFor (u, ex), absent_clauses (u, ex)), ("ex", Expressions u, expression_clauses u)] end
      (* and the variables of Stage04 *)
      val th = if stage < 4 then th else M.without [letters ()] (values (generalisation "u" (discharge law_of_letters th)) [R.Letters])
      val th = with_class (M.meaning ("sq", proof_class, proof_clauses)) th
      val th = with_class (M.meaning ("re", Replaced (w, f, nf) (ls, oc), replaced_clauses (w, f, nf) (ls, oc))) th
      val th = with_class (M.meaning ("le", Exchanged (w, f), exchanged_clauses (w, f))) th
      val th = if stage > 0 then th else with_class (M.meaning ("pr", Proofs base (s, w), clauses0)) th
      val th = with_class (M.meaning ("s", SetAxiomsFor (w, f, nf), set_axiom_clauses (w, f, nf))) th
      val th = for_basic_classes (discharge all_in_w th)
      val th = values (generalisation "w" th) [AllSets]
      val in_all = generalisation "k.x" (discharge (Set x) (by [N.member (x, AllSets), assume (Set x)] (In (x, AllSets))))
    in use (is (case statement th of Implies (h, _) => h | _ => raise Fail "with_definitions") in_all) th end
end;

functor StageChecker (structure Before : STAGE03 structure S : STAGE04 where type stage03 = Before.theorem
                      val definitions : Kernel.theorem list
                      val stage : int) =                   (* 0, 1, 2, 3 or 4 *)
struct
  structure Setting = StageSetting (structure Before = Before structure S = S val definitions = definitions val stage = stage)
  open Terms S Setting.M.H.Tools.Rules Setting.M Names Setting.M.H CodeNames QuantifierNames SequentNames ReplacementNames LeibnizNames ExpressionNames AxiomNames ProgramNames ProofNames CheckerNames Setting
  structure Lists_ = ProofLists (structure Before = Before structure S = S val definitions = definitions)

  (* ---- what occurs in the empty list and in cons (p, l) ---- *)
  val x = v "k.x"
  fun laws_of_lists (f, ls, oc, occurring) =
    let
      fun parts_are_sets ts = List.concat (List.map (fn t => [set_from f t, set_from ls t]) ts)
      fun by_occurring (x, l) goal known proof =
        I.by_cases occurring (occurs_clauses (f, ls)) (Ordered (x, l)) goal (fn n => fn h =>
          let
            val [p', q', l'] = List.map v ["p'", "q'", "l'"]
            val other = if n = 0 then Cons (p', l') else Cons (q', l')
            val known = h :: code_set 6 [p', l'] :: code_set 6 [q', l'] :: parts_are_sets [p', q', l'] @ known
            val e = by (pair_parts (x, l) (p', other) :: known) (And (Equal (x, p'), Equal (l, other)))
          in proof n (and_left e) (and_right e) known end)
      val not_in_nil =
        close ["k.x"] (discharge (Set x) (by_occurring (x, Nil) False [assume (Set x), code_set 5 []] (fn n => fn _ => fn e => fn known =>
          by (e :: codes_law "nil and cons" [v (if n = 0 then "p'" else "q'"), v "l'"] :: known) False)))
      val in_cons =                                        (* x, p, l *)
        let
          val sets = List.map Set [x, p, l]
          val known = code_set 6 [p, l] :: List.map assume sets
          val goal = Or (Equal (x, p), In (Ordered (x, l), oc))
          val th = by_occurring (x, Cons (p, l)) goal known (fn n => fn e_x => fn e => fn known =>
            let
              val first = v (if n = 0 then "p'" else "q'")
              val parts = by (e :: codes_law "cons" [p, l, first, v "l'"] :: known) (And (Equal (p, first), Equal (l, v "l'")))
            in if n = 0 then by [Q.transitive e_x (Q.symmetric (and_left parts))] goal
               else by [Q.replace [e_x, and_right parts] (by known (In (Ordered (v "p'", v "l'"), oc))) (In (Ordered (x, l), oc))] goal end)
        in close ["k.x", "p", "l"] (given sets th) end
    in (not_in_nil, in_cons) end
  (* the formulas, lists and relations of Stage01 to Stage03, and those of Stage04. free: the variable i is not free in y *)
  val i = v "i"
  type lists = {f : term, oc : term, laws : theorem * theorem, free : term -> formula}
  val old_lists : lists = {f = f, oc = oc, laws = laws_of_lists (f, ls, oc, occurring), free = fn y => In (Ordered (i, y), nf)}
  val new_lists : lists = {f = f4, oc = oc4, laws = laws_of_lists (f4, ls4, oc4, occurring4), free = fn y => In (Triple (Letter i, F, y), nx)}

  (* ---- what each fact means ---- *)
  fun formulas ts = List.map (fn t => In (t, f)) ts
  fun all_of ps = case List.rev ps of last :: rest => List.foldl And last rest | [] => Not False
  fun meaning_of n ts =
    case (n, ts) of
      (0, [p]) => In (p, f)
    | (1, [i, p]) => all_of [In (p, f), In (Ordered (i, p), nf)]
    | (2, [j, i, p]) => all_of [In (p, f), In (Triple (j, i, p), ff)]
    | (3, [j, i, p, q]) => all_of (formulas [p, q] @ [In (Quadruple (j, i, p, q), su)])
    | (4, [l]) => In (l, ls)
    | (5, [p, l]) => all_of [In (p, f), In (l, ls), In (Ordered (p, l), oc)]
    | (6, [i, l]) => all_of [In (l, ls), SequentNames.free_in_none (f, oc, nf) (i, l)]
    | (7, [l, m]) => all_of [In (l, ls), In (m, ls), contained (f, oc) (l, m)]
    | (8, [l, p]) => all_of [In (l, ls), In (p, f), In (Ordered (l, p), sq)]
    | (9, [p]) => all_of [In (p, f), In (p, s)]
    | (10, [l, a, b, x, y]) => all_of (In (l, ls) :: formulas [a, b, x, y] @ [In (Fivefold (l, a, b, x, y), re)])
    | (11, [i, j, x, y]) => all_of (formulas [x, y] @ [In (Quadruple (i, j, x, y), le)])
    | (12, [p]) => In (p, old)
    | (13, [k, x]) => In (Ordered (k, x), ex)
    | (14, [i, k, x]) => In (Triple (i, k, x), nx)
    | (15, [a, i, k, x, y]) => In (Fivefold (a, i, k, x, y), sx)
    | (16, [l]) => In (l, ls4)
    | (17, [p, l]) => all_of [In (p, f4), In (l, ls4), In (Ordered (p, l), oc4)]
    | (18, [i, l]) => all_of [In (l, ls4), ExpressionNames.absent_in_all (f4, oc4, nx) (i, l)]
    | (19, [l, m]) => all_of [In (l, ls4), In (m, ls4), contained (f4, oc4) (l, m)]
    | (20, [l, p]) => all_of [In (l, ls4), In (Ordered (l, p), th4)]
    | (21, [p]) => all_of [In (p, f), In (p, pr)]
    | _ => raise Fail "meaning_of"
  fun numbered xs = ListPair.zip (List.tabulate (List.length xs, fn i => i), xs)
  (* z: for each number n, if z is n with some sets, then what this fact means holds for them *)
  fun means n k z =
    let val ks = List.tabulate (k, fn i => "k.n" ^ Int.toString i)
        val vs = List.map v ks
    in every ks (chain (List.map Set vs @ [Equal (z, Ordered (number n, tuple vs))]) (meaning_of n vs)) end
  fun property z = all_of (List.map (fn (n, k) => means n k z) parts_of)
  (* the value of a pattern is a set, if the variables are sets *)
  fun value_set known pattern =
    case pattern of
      X x => by known (Set (v x)) | K _ => is (Set No_parts) N.empty_is_set
    | D (a, b) => by [pair_set (value a, value b), value_set known a, value_set known b] (Set (value pattern))
    | C (n, a) => by [pair_set (number n, value a), number_set n, value_set known a] (Set (value pattern))
  (* what a premise means, from its property *)
  fun premise_means known pattern =
    let
      val (n, parts) = fact_parts pattern
      val ts = List.map value parts
      val z = value pattern
      val h = by known (means n (List.length ts) z)
      val all_sets = tuple_sets ts @ number_set n :: List.map (value_set known) parts
    in is (meaning_of n (List.map code parts)) (by (values h ts :: Q.reflexive z :: all_sets) (meaning_of n ts)) end
  (* the property of the fact n for the terms ts, from its meaning *)
  fun has_property known (n, ts) th =
    let
      val z = Ordered (number n, tuple ts)
      val tuple_set = by (tuple_sets ts @ known) (Set (tuple ts))
      fun one (m, k) =
        let
          val names = List.tabulate (k, fn i => "k.n" ^ Int.toString i)
          val vs = List.map v names
          val e = Equal (z, Ordered (number m, tuple vs))
          val hyps = List.map Set vs @ [e]
          val sets = List.map assume hyps
          val both = by (pair_parts (number n, tuple ts) (number m, tuple vs) :: number_set n :: number_set m :: tuple_set :: tuple_sets vs @ sets)
            (And (Equal (number n, number m), Equal (tuple ts, tuple vs)))
          val inner =
            if m = n then
              let val all = and_right both :: tuple_parts ts vs @ tuple_sets ts @ tuple_sets vs @ sets @ known
                  val equal = if k = 1 then [and_right both] else List.map (fn (t, x) => by all (Equal (t, x))) (ListPair.zipEq (ts, vs))
              in Q.replace equal th (meaning_of n vs) end
            else by [if n < m then less (n, m) else less (m, n), and_left both, Q.symmetric (and_left both)] (meaning_of m vs)
        in close names (given hyps inner) end
    in by (List.map one parts_of) (property z) end

  (* ---- each rule gives facts that hold ---- *)
  fun rule_holds (n, {variables, different, premises, result} : rule) = fn known =>
    let
      val known = known @ List.map (fn x => by known (Set (v x))) variables
      val (fact, parts) = fact_parts result
      val ts = List.map code parts
      val goal = meaning_of fact ts
      val premise_facts = List.map (premise_means known) premises
      val sets = List.filter (fn h => case statement h of Implies (Forall _, _) => true | _ => false) known
      val differ = List.concat (List.map (fn (a, b) => let val h = is (Not (Equal (code a, code b))) (by known (Not (Equal (value a, value b))))
        in [h, discharge (Equal (code b, code a)) (use (Q.symmetric (assume (Equal (code b, code a)))) h)] end) different)
      val in_w = List.map (fn x => values (assume all_in_w) [v x]) variables
      val laws = List.concat (List.map code_laws (List.concat (List.map (fn a => #2 (fact_parts a)) (result :: premises))))
      val known' = premise_facts @ differ @ in_w @ laws @ sets @ tuple_sets ts @
        List.concat (List.map (fn a => tuple_sets (List.map code (#2 (fact_parts a)))) premises)
      (* the parts of the facts of Stage04: which are formulas, that lists of formulas are lists,
         and that letters are its variables *)
      val for_stage04 = if n < List.length R.stage03_rules then [] else
        closed_by lists4 0 [] :: closed_by lists4 1 [p, l] :: closed_by lists4 1 [q, l] ::
        List.map (fn t => values f4_law [t]) (List.concat (List.map (fn a => List.map code (#2 (fact_parts a))) (result :: premises))) @
        List.map (fn x => values (assume all_letters) [v x]) variables
      val known' = for_stage04 @ known'
      val y = v "seq.x"
      (* in the empty list, and in cons (p, l), each formula y has the property goal y. in_l: this holds for l *)
      fun in_nil ({f, oc, laws = (not_in_nil, _), ...} : lists) goal =
        generalisation "seq.x" (by [values not_in_nil [y], set_from f y] (each (f, oc) (y, Nil) (goal y)))
      fun in_longer ({f, oc, laws = (_, in_cons), ...} : lists) goal in_l =
        let val e = Equal (y, p)
            val at_p = discharge e (Q.replace [assume e] (by known' (goal p)) (goal y))
        in generalisation "seq.x" (by (at_p :: values (by known' in_l) [y] :: values in_cons [y, p, l] :: set_from f y :: sets)
             (each (f, oc) (y, Cons (p, l)) (goal y))) end
      fun in_m ({oc, ...} : lists) y = In (Ordered (y, m), oc)
      val th = case List.nth (by_clauses, n) of
          SOME (system, c, ts) => by (closed_by system c ts :: List.map Q.reflexive ts @ List.map (Q.reflexive o v) variables @ known') goal
        | NONE => (case n of
              26 => by (in_nil old_lists (#free old_lists) :: known') goal
            | 27 => by (in_longer old_lists (#free old_lists) (SequentNames.free_in_none (f, oc, nf) (i, l)) :: known') goal
            | 28 => by (in_nil old_lists (in_m old_lists) :: known') goal
            | 29 => by (in_longer old_lists (in_m old_lists) (contained (f, oc) (l, m)) :: known') goal
            | 85 => by (in_nil new_lists (#free new_lists) :: known') goal
            | 86 => by (in_longer new_lists (#free new_lists) (ExpressionNames.absent_in_all (f4, oc4, nx) (Letter i, l)) :: known') goal
            | 87 => by (in_nil new_lists (in_m new_lists) :: known') goal
            | 88 => by (in_longer new_lists (in_m new_lists) (contained (f4, oc4) (l, m)) :: known') goal
            | _ => by known' goal)
      val values_here = List.map value parts
      val value_sets = List.map (value_set sets) parts
    in is (property (value result)) (has_property value_sets (fact, values_here) (is (meaning_of fact values_here) th)) end
  and each (f, oc) (y, l) goal = Implies (In (y, f), Implies (In (Ordered (y, l), oc), goal))
  val facts_hold = #induction system ("k.z", property (v "k.z"))
    (ListPair.mapEq (fn (goal, proof) => prove goal proof) (#goals system ("k.z", property (v "k.z")), List.map rule_holds (numbered rules)))

  (* l, x: if they are sets, and the rules prove the fact (8, (l, x)), or in Stage04 (20, (l, x)), then x is provable from the list l
     in the stage, with the axioms of set theory. The variables of formulas are all sets, in Stage04 all letters. In Stage00 there is no l,
     and the fact is (21, x). subject: l and x, or only x *)
  val subject_names = if stage = 0 then ["k.x"] else ["k.l", "k.x"]
  val subject = List.map v subject_names
  val subject_sets = List.map Set subject
  val rules_are_correct =
    let
      val fact = Ordered (number proved_number, tuple subject)
      val hyps = subject_sets @ [In (fact, facts)]
      val known = List.map assume hyps
      val h = use (List.last known) (values facts_hold [fact])
      val means_it = by [h] (means proved_number (List.length subject) fact)
      val th = by (values means_it subject :: Q.reflexive fact :: known) (meaning_of proved_number subject)
      val th = close subject_names (given hyps (by [th] (In (tuple subject, if stage = 4 then th4 else if stage = 0 then pr else sq))))
      val th = with_class (M.meaning ("k.facts", Clauses.Least clauses, clauses)) th
    in with_definitions (all_letters, sets_are_letters) th end

  (* k.s, k.y, k.l, k.x: sets; if the checker for these rules gives the list k.y for the steps k.s, and this fact occurs in
     it, then x is provable from l in the stage. law is what Checker.checker_law says about these rules *)
  fun accepted law =
    let
      val [st, y] = List.map v ["k.s", "k.y"]
      val fact = Ordered (number proved_number, tuple subject)
      val hyps = [Set st, Set y] @ subject_sets
      val sets = List.map assume hyps
      val fact_set = by (tuple_sets subject @ [pair_set (number proved_number, tuple subject), number_set proved_number] @ sets) (Set fact)
      val gives = In (Triple (coded (checker rules), st, y), Results)
      val there = In (Ordered (fact, y), Listed)
      val follows = List.foldl (fn (h, th) => use h th) (values law [st, y, fact])
        ([List.nth (sets, 0), List.nth (sets, 1), fact_set] @ List.map assume [gives, there])
      val th = List.foldl (fn (h, th) => use h th) (values rules_are_correct subject) (List.drop (sets, 2) @ [follows])
    in close (["k.s", "k.y"] @ subject_names) (given (hyps @ [gives, there]) th) end

  (* x is provable from l in the stage, by one run of the checker. law as above, run: the theorem that the checker gives for some steps
     a list with this fact in front, as Checker.checker_result proves it. l, x, rest: written out, rest is the rest of the list *)
  fun by_checker law (steps, l, x, rest) run = by_checker_for law (steps, [l, x], rest) run
  (* parts: l and x, or in Stage00 only x *)
  and by_checker_for law (steps, parts, rest) run =
    let
      fun tree_set t = case t of
          Number n => number_set n | Nothing => is (Set No_parts) N.empty_is_set | Program _ => raise Fail "by_checker"
        | Pair_tree (a, b) => by [pair_set (tree_term a, tree_term b), tree_set a, tree_set b] (Set (tree_term t))
      val fact = with_number (proved_number, parts)
      val (y, z) = (v "x", v "l")
      val in_front =                                       (* x, l: x occurs in the list cons (x, l) *)
        let val hyps = [Set y, Set z]
        in with_class (M.meaning ("pf.oc", Listed, listed_clauses)) (close ["x", "l"] (given hyps (Lists_.first_in (List.map assume hyps) (y, z)))) end
      val first = List.foldl (fn (t, th) => use (tree_set t) th) (values in_front [tree_term fact, tree_term rest]) [fact, rest]
      val given_here = [tree_set steps, tree_set (cons_tree (fact, rest))] @ List.map tree_set parts @ [run, first]
      val th = values (accepted law) ([tree_term steps, tree_term (cons_tree (fact, rest))] @ List.map tree_term parts)
      val th = List.foldl (fn (h, th) => use (case statement th of Implies (p, _) => is p h | _ => raise Fail "by_checker") th) th given_here
    in th end
end;
