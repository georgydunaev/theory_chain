(* theory_chain/SetTheory/inductive.ML: inductive definitions, proved in Stage04: the least class closed under clauses. Load
   after tools.ML. Untrusted: each step is made by S. *)
structure Clauses =
struct
  open Terms
  (* for all variables: if side, and the premises are in the class, then the result is in the class, if it is a set *)
  type clause = {variables : variable list, side : formula, premises : term list, result : term}
  (* the bound names of a definition: the class, its elements, and class.x for the variable x of a clause. Nothing else has such a
     name. So all formulas about one definition have the same bound names, and no name must be changed when a term is put in *)
  val (class_name, element_name) = ("class.k", "class.x")
  fun variable_name x = "class.." ^ x
  fun formula c ({variables, side, premises, result} : clause) =
    let
      val p = List.foldr Implies (In (result, c)) (side :: List.map (fn t => In (t, c)) premises @ [Set result])
      fun bound (x, p) = let val z = variable_name x in Forall (z, substitute (Variable z, x, p)) end
    in List.foldr bound p variables end
  fun names ({variables, side, premises, result} : clause) =
    variables @ Terms.variables side @ List.concat (List.map variables_of_term (result :: premises))
  fun body clauses t =
    let val k = Variable class_name in Forall (class_name, List.foldr Implies (In (t, k)) (List.map (formula k) clauses)) end
  (* c is a class with these clauses: it is closed under them, and it is in every class that is closed under them *)
  fun hypotheses c clauses =
    let
      val (k, x) = (Variable class_name, Variable element_name)
      val least = Forall (element_name, Implies (In (x, c), In (x, k)))
    in List.map (formula c) clauses @ [Forall (class_name, List.foldr Implies least (List.map (formula k) clauses))] end
  (* the class of all sets that are in every class closed under the clauses *)
  fun Least clauses = Class (element_name, body clauses (Variable element_name))
end;

functor Inductive (structure Before : STAGE03 structure S : STAGE04 where type stage03 = Before.theorem
                   val definitions : Kernel.theorem list) :
sig
  type definition = {class : Terms.term, closed : S.theorem list,
                     goals : Terms.variable * Terms.formula -> Terms.formula list,
                     induction : Terms.variable * Terms.formula -> S.theorem list -> S.theorem,
                     cases : unit -> S.theorem}
  (* class: the least class. closed: it is closed under each clause.
     induction (x, p) steps: (all x ((x in class) -> p)). The steps are proofs of goals (x, p), one for each clause:
       for all variables, if side, and each premise t is in the class and p[t/x], and the result r is a set, then p[r/x].
       The variables of the clauses must not be free in p.
     cases (): (all x ((x in class) -> (c1 or (c2 or ...)))). For a clause, c is: there are values for its variables with
       (side and (the premises are in the class and ((the result is a set) and (x = the result)))) *)
  val define : Clauses.clause list -> definition
  (* by_cases d clauses t goal proof: ((t in class) -> goal), for the definition d with these clauses. proof n h is the proof of
     goal for the n-th clause. h: (side and (the premises are in the class and ((the result is a set) and (t = the result)))), where
     each variable x of the clause has the name x' *)
  val by_cases : definition -> Clauses.clause list -> Terms.term -> Terms.formula -> (int -> S.theorem -> S.theorem) -> S.theorem
  (* assumed c clauses: the same for a variable c, with Clauses.hypotheses c clauses as assumptions. So a proof about large
     classes can use variables. defined c clauses: the hypotheses, proved for c, the least class, perhaps with other names for
     bound variables *)
  val assumed : Terms.term -> Clauses.clause list -> definition
  val defined : Terms.term -> Clauses.clause list -> S.theorem list
end =
struct
  structure Tools = Tools (structure Before = Before structure S = S val definitions = definitions)
  open Terms S Tools.Rules Tools Clauses
  type definition = {class : term, closed : theorem list, goals : variable * formula -> formula list,
                     induction : variable * formula -> theorem list -> theorem, cases : unit -> theorem}
  (* as close, but with the bound names of Clauses.formula *)
  fun close_clause xs th =
    let fun bound (x, th) = let val z = variable_name x in S.generalisation z (all_elim (Variable z) (S.generalisation x th)) end
    in List.foldr bound th xs end
  fun open_variables ({variables, ...} : clause) th = List.foldl (fn (x, th) => all_elim (Variable x) th) th variables

  (* the rules for the class least, from the theorems closed, and from every: every x c is the theorem that x is in the class c,
     if x is in least and c is closed under each clause *)
  fun rules least clauses closed_theorems every_class : definition =
    let
      val used = variables_of_term least @ List.concat (List.map names clauses)
      val k = L.other_than used
      fun goal (x, p) ({variables, side, premises, result} : clause) =
        every variables (chain (side :: List.concat (List.map (fn t => [In (t, least), put_in (t, x, p)]) premises) @ [Set result])
          (put_in (result, x, p)))
      fun goals xp = List.map (goal xp) clauses
      fun induction (x, p) steps =
        let
          val _ = if List.length steps = List.length clauses then () else raise Fail "induction: one step for each clause"
          val c = Class (x, And (In (Variable x, least), p))
          fun in_c t = Q.replace [] (N.member (t, c)) (Iff (In (t, c), And (Set t, And (In (t, least), put_in (t, x, p)))))
          fun closed_c (clause as {variables, side, premises, result} : clause, (step, inside)) =
            let
              val given_here = side :: List.map (fn t => In (t, c)) premises @ [Set result]
              val th = by (open_variables clause (Q.replace [] step (goal (x, p) clause)) :: open_variables clause inside ::
                           in_c result :: List.map in_c premises @ List.map assume given_here) (In (result, c))
            in close_clause variables (given given_here th) end
          val all = ListPair.mapEq closed_c (clauses, ListPair.zipEq (steps, closed_theorems))
          val h = In (Variable x, least)
          val th = use (assume h) (every_class x c)
          val in_class = List.foldl (fn (closed, th) => use closed th) th all
        in generalisation x (discharge h (by [in_c (Variable x), in_class] p)) end

      fun cases () =
        let
          val x = L.other_than (k :: used)
          fun parts ({side, premises, result, ...} : clause) =
            List.foldr And (Equal (Variable x, result)) (side :: List.map (fn t => In (t, least)) premises @ [Set result])
          (* the variables of the clause get new names, since they may be free in the term for x *)
          fun renamed (clause as {variables, ...} : clause) =
            List.foldr (fn (y, (ys, p)) => let val z = L.other_than (x :: k :: ys @ Terms.variables p @ used)
                                           in (z :: ys, substitute (Variable z, y, p)) end) ([], parts clause) variables
          fun one clause = let val (ys, p) = renamed clause in some ys p end
          val any = case List.rev (List.map one clauses) of
              last :: rest => List.foldl Or last rest | [] => raise Fail "define: no clause"
          fun step (i, clause as {variables, side, premises, result} : clause) =
            let
              val given_here = side :: List.concat (List.map (fn t => [In (t, least), put_in (t, x, any)]) premises) @ [Set result]
              val here = by (Q.reflexive result :: List.map assume given_here) (put_in (result, x, parts clause))
              fun up (y :: ys) (Implies (Forall (z, Implies (p, False)), False)) =
                    witness (Variable y, z, p) (up ys (substitute (Variable y, z, p)))
                | up _ p = Q.replace [] here p
              (* the i-th of n formulas that are connected by "or" *)
              fun part _ 1 p = up variables p
                | part 0 _ (Implies (Implies (p, _), q)) = or_left (up variables p) q
                | part i n (Implies (Implies (p, _), q)) = or_right p (part (i - 1) (n - 1) q)
                | part _ _ _ = raise Fail "define: not a formula (p or q)"
              val th = part i (List.length clauses) (put_in (result, x, any))
            in close variables (given given_here th) end
        in induction (x, any) (List.map step (ListPair.zip (List.tabulate (List.length clauses, fn i => i), clauses))) end
    in {class = least, closed = closed_theorems, goals = goals, induction = induction, cases = cases} end

  (* the definition, and: for each x in the class, x is in every closed class k *)
  fun define_with_law clauses =
    let
      val least = Least clauses
      val k = class_name
      (* t is in the class iff t is a set, and t is in every closed class k. Both directions are proved for a variable z *)
      val z = Variable element_name
      val law = Q.replace [] (N.member (z, least)) (Iff (In (z, least), And (Set z, body clauses z)))
      val z_in = In (z, least)
      val inside_all = generalisation element_name (discharge z_in (and_right (use (assume z_in) (and_left law))))
      val back_all = generalisation element_name (discharge (Set z) (discharge (body clauses z)
        (use (and_intro (assume (Set z)) (assume (body clauses z))) (and_right law))))
      fun closed (clause as {variables, side, premises, result} : clause) =
        let
          val hyps = List.map (formula (Variable k)) clauses
          (* t is in each closed class k *)
          fun inside t =
            List.foldl (fn (h, th) => use (assume h) th) (all_elim (Variable k) (use (assume (In (t, least))) (all_elim t inside_all))) hyps
          val step = use (assume side) (open_variables clause (assume (formula (Variable k) clause)))
          val th = use (assume (Set result)) (List.foldl (fn (t, th) => use (inside t) th) step premises)
          val all = generalisation k (given hyps th)
          val set = Q.replace [] (assume (Set result)) (put_in (result, element_name, Set z))
          val given_here = side :: List.map (fn t => In (t, least)) premises @ [Set result]
        in close_clause variables (given given_here (use all (use set (all_elim result back_all)))) end
      fun every_class x c =
        let val h = In (Variable x, least)
        in discharge h (at [c] (use (assume h) (all_elim (Variable x) inside_all))
             (chain (List.map (formula c) clauses) (In (Variable x, c)))) end
    in (rules least clauses (List.map closed clauses) every_class, inside_all) end
  fun define clauses = #1 (define_with_law clauses)

  fun assumed c clauses =
    let
      val all = List.map assume (hypotheses c clauses)
      val n = List.length clauses
      val least = List.nth (all, n)
      fun every_class x d =
        let
          val h = In (Variable x, c)
          val all = at [d] least (chain (List.map (formula d) clauses) (Forall (x, Implies (h, In (Variable x, d)))))
          val hyps = List.map (formula d) clauses
          val inside = all_elim (Variable x) (List.foldl (fn (p, th) => use (assume p) th) all hyps)
        in discharge h (given hyps (use (assume h) inside)) end
    in rules c clauses (List.take (all, n)) every_class end

  fun defined c clauses =
    let
      val ({class, closed, ...}, inside_all) = define_with_law clauses
      val (k, x) = (Variable class_name, Variable element_name)
      val (h, hyps) = (In (x, class), List.map (formula k) clauses)
      val th = List.foldl (fn (p, th) => use (assume p) th) (all_elim k (use (assume h) (all_elim x inside_all))) hyps
      val least = generalisation class_name (given hyps (generalisation element_name (discharge h th)))
      val equal = Q.equal [] (class, c)
    in ListPair.mapEq (fn (p, th) => Q.replace [equal] th p) (hypotheses c clauses, closed @ [least]) end

  fun by_cases ({class, cases, ...} : definition) clauses t goal proof =
    let
      fun primed ({variables, side, premises, result} : clause) =
        let
          (* t may have a variable of the clause: so its place is kept free until the variables have their new names *)
          val body = List.foldr And (Equal (Variable "class.t", result)) (side :: List.map (fn t => In (t, class)) premises @ [Set result])
          val body = List.foldl (fn (x, p) => substitute (Variable (x ^ "'"), x, p)) body (List.rev variables)
        in (List.map (fn x => x ^ "'") variables, substitute (t, "class.t", body)) end
      val all = List.map primed clauses
      fun either [(xs, p)] = some xs p
        | either ((xs, p) :: rest) = Or (some xs p, either rest)
        | either [] = raise Fail "by_cases"
      fun one (n, (xs, p)) =
        let fun open_all [] h = proof n (Q.replace [] h p)
              | open_all (x :: xs) h = take x h (open_all xs)
            val whole = some xs p
        in discharge whole (open_all xs (assume whole)) end
      val steps = List.map one (ListPair.zip (List.tabulate (List.length all, fn n => n), all))
      val h = assume (In (t, class))
      fun join [th] c = use c th
        | join (th :: rest) c = (case statement c of
              Implies (_, q) => or_elim c th (discharge q (join rest (assume q))) | _ => raise Fail "by_cases")
        | join [] _ = raise Fail "by_cases"
    in discharge (In (t, class)) (join steps (Q.replace [] (use h (Q.put t (cases ()))) (either all))) end
end;
