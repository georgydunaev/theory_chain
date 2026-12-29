(* theory_chain/SetTheory/expressions_test.ML: cases in which the definitions of expressions.ML must hold or must fail. Load after
   expressions.ML and ../Stage01/kernel_test.ML (check, finish). *)
structure ET = Expressions4 (structure Before = Stage03 structure S = Stage04 val definitions = []);
val _ =
  let
    open Terms Stage04 ET ET.M Names ET.M.H CodeNames QuantifierNames SequentNames LeibnizNames ExpressionNames
    fun test name th hyps p =
      let val th = given hyps th
      in check ("expressions: " ^ name) (List.null (assumptions th) andalso statement th = chain hyps p) end
    val ex_hyps = Clauses.hypotheses ex (expression_clauses u)
    val nx_hyps = Clauses.hypotheses nx (absent_clauses (u, ex))
    val sx_hyps = Clauses.hypotheses sx (put_clauses (u, ex, nx))
    val names = [In (i, u), In (j, u), In (k, u), differ (i, j), differ (i, k), differ (j, k)]
    val turned = List.map (fn (s, t) => discharge (Equal (s, t)) (Q.symmetric (assume (Equal (s, t)))))
      [(j, i), (k, i), (k, j)]
    val known = List.map assume names @ turned @ List.map (set_from u) [i, j, k]
    val no_class = no_class_is_a_variable (u, ex)
    val term = clause_of expressions
    fun variable i = term 4 [i] [T, i] known
    fun member (i, j) = term 1 [i, j] [F, Member (i, j)] (variable i :: variable j :: known)
    fun primed x = v (x ^ "'")
    fun impossible relation clauses ts proof = invert relation clauses ts False known proof

    val russell = Abstract (i, Negation (Member (i, i)))
    val russell_term =
      let val bottom = term 0 [] [F, Bottom] known
          val no = term 2 [Member (i, i), Bottom] [F, Negation (Member (i, i))] (bottom :: member (i, i) :: known)
      in term 5 [i, Negation (Member (i, i))] [T, russell] (no :: known) end
    val no_formula = invert expressions (expression_clauses u) [F, Abstract (i, p)] False [assume (Set i), assume (Set p)]
      (fn _ => fn _ => fn _ => raise Fail "a case is left")
    (* the variable i is free in the term i *)
    fun free_in_itself i = impossible absent (absent_clauses (u, ex)) [i, T, i] (fn n => fn known => fn es =>
      case n of
        5 => by (Q.transitive (Q.symmetric (List.last es)) (hd es) :: known) False
      | 7 => class_or_variable (absent_to_expression known (primed "i", F, primed "p") :: known) es
      | _ => class_or_variable known es)
    fun free_in_member (i, (a, b)) = impossible absent (absent_clauses (u, ex)) [i, F, Member (a, b)] (fn _ => fn known => fn es =>
      let val back = List.map Q.symmetric es
          fun moved t t' = Q.replace back (by known (In (Triple (primed "i", T, t'), nx))) (In (Triple (i, T, t), nx))
      in by [if a = i then moved a (primed "a") else moved b (primed "b"), free_in_itself i] False end)
    (* i is free in (all j x) and in {j | x}, if it is free in the formula x and is not j. First for variables i, j, x *)
    fun inside_law kind =
      let
        val x = v "x"
        val hyps = [In (i, u), In (j, u), differ (i, j), is_a F x, Set x, Not (In (Triple (i, F, x), nx))]
        val known = List.map assume hyps @ List.map (set_from u) [i, j]
        val th = invert absent (absent_clauses (u, ex)) [i, kind, if kind = F then All (j, x) else Abstract (j, x)] False known (fn n => fn known => fn es =>
          if n = 5 then class_or_variable known es                                  (* the class term is a variable *)
          else if n = 3 orelse n = 6 then by (Q.transitive (hd es) (Q.symmetric (List.nth (es, 1))) :: known) False       (* j is i *)
          else by (Q.replace (List.map Q.symmetric es) (by known (In (Triple (primed "i", F, primed "p"), nx))) (In (Triple (i, F, x), nx)) :: known) False)
      in close ["i", "j", "x"] (given hyps th) end
    val (inside_all, inside_class) = (inside_law F, inside_law T)
    fun free_inside (i, j, kind, x) x_in inner =
      by (values (if kind = F then inside_all else inside_class) [i, j, x] :: x_in :: code_is_set known x :: inner :: known)
        (Not (In (Triple (i, kind, if kind = F then All (j, x) else Abstract (j, x)), nx)))
    val ij = Member (i, j)
    val free = free_inside (i, j, T, ij) (member (i, j)) (free_in_member (i, (i, j)))
    val bound = clause_of absent 6 [i, Member (i, i)] [i, T, Abstract (i, Member (i, i))] (member (i, i) :: known)

    (* a class term for the variable i in (i in k) *)
    val s = Abstract (j, Member (j, j))
    val s_term = term 5 [j, Member (j, j)] [T, s] (member (j, j) :: known)
    val put_term =
      let val here = s_term :: known
          val one = clause_of put 1 [s, i] [s, i, T, i, s] here
          val not_in = clause_of absent 5 [i, k] [i, T, k] known
          val two = clause_of put 0 [s, i, T, k] [s, i, T, k, k] (not_in :: here)
      in clause_of put 2 [s, i, i, k, s, k] [s, i, F, Member (i, k), Member (s, k)] (one :: two :: here) end
    (* j is free in {k | (j in k)}: so this term cannot be put for i in (all j (i in j)) *)
    val c = Abstract (k, Member (j, k))
    val x = v "x"
    val c_free = free_inside (j, k, T, Member (j, k)) (member (j, k)) (free_in_member (j, (j, k)))
    (* first for variables t and p in place of the large codes *)
    val (t, whole) = (v "t", All (j, p))
    val either = Or (In (Triple (i, F, whole), nx), In (Triple (j, T, t), nx))
    val sets = [Set t, Set i, Set j, Set p, Set x]
    val put_all = close ["t", "i", "j", "p", "x"] (given sets (
      invert put (put_clauses (u, ex, nx)) [t, i, F, whole, x] either (List.map assume sets) (fn n => fn known => fn es =>
        let val back = List.map Q.symmetric es
        in if n = 0 then by [Q.replace back (by known (In (Triple (primed "i", primed "k", primed "p"), nx))) (In (Triple (i, F, whole), nx))] either
           else by [Q.replace back (by known (In (Triple (primed "j", T, primed "s"), nx))) (In (Triple (j, T, t), nx))] either end)))
    val captured =
      let val here = assume (Set x) :: member (i, j) :: member (j, k) :: known
          val i_free = free_inside (i, j, F, ij) (member (i, j)) (free_in_member (i, (i, j)))
      in by (values put_all [c, i, j, ij, x] :: List.map (code_is_set here) [c, ij] @ [i_free, c_free] @ here)
           (Not (In (Fivefold (c, i, F, All (j, ij), x), sx))) end
  in
    test "{i | not (i in i)} is a term" russell_term (ex_hyps @ names) (is_a T russell);
    test "a class term is no formula" no_formula (ex_hyps @ [Set i, Set p]) (Not (is_a F (Abstract (i, p))));
    test "i is free in {j | (i in j)}" free (no_class :: ex_hyps @ nx_hyps @ names) (Not (In (Triple (i, T, Abstract (j, ij)), nx)));
    test "i is not free in {i | (i in i)}" bound (ex_hyps @ nx_hyps @ names) (In (Triple (i, T, Abstract (i, Member (i, i))), nx));
    test "a class term for i: (i in k) becomes ({j | (j in j)} in k)" put_term (ex_hyps @ nx_hyps @ sx_hyps @ names)
      (In (Fivefold (s, i, F, Member (i, k), Member (s, k)), sx));
    test "a variable of the term would be captured: {k | (j in k)} for i in (all j (i in j))" captured
      (no_class :: ex_hyps @ nx_hyps @ sx_hyps @ names @ [Set x]) (Not (In (Fivefold (c, i, F, All (j, ij), x), sx)));
    finish ()
  end;
