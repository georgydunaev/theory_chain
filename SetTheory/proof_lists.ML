(* theory_chain/SetTheory/proof_lists.ML: proofs as finite lists, proved in Stage04. Load after natural.ML. Untrusted: each step is
   made by S.

   The rules of a logic are the clauses of an inductive definition (inductive.ML), as in natural.ML for Stage01, and its theorems
   are the least class c. Here a proof is a list of codes. Each of them follows by one rule from codes that come later in the
   list, so the last step of the proof is at the front. Proved for any clauses: x is in c iff x occurs in some proof. This is the
   first part of 4.2 in ../STEPS.txt: a program can not look for a proof in c, but it can read a list. *)
structure ProofNames =
struct
  local
    open Terms Names Symbols CodeNames QuantifierNames
    val v = Variable
    val (p, q, l) = (v "p", v "q", v "l")
    val list = "pf.l"                                      (* no variable of a clause has a name with a point *)
    fun all_of ps = case List.rev ps of last :: rest => List.foldl And last rest | [] => Not False
    fun clause xs side premises result : Clauses.clause = {variables = xs, side = all_of side, premises = premises, result = result}
    val listed_clauses' =
      [clause ["p", "l"] (List.map Set [p, l]) [] (Ordered (p, Cons (p, l))),
       clause ["p", "q", "l"] (List.map Set [p, q, l]) [Ordered (p, l)] (Ordered (p, Cons (q, l)))]
    val listed = symbol "listed" [] (Clauses.Least listed_clauses')
  in
    (* (x, l): x occurs in the list l. Here the parts of a list are any sets, in natural.ML they are formulas *)
    val listed_clauses = listed_clauses'
    val Listed = listed []
    (* the proofs for the rules in clauses: the empty list, and with l also each list cons (r, l), where r is the result of a clause
       whose side condition holds and whose premises occur in l. oc: the class Listed *)
    fun proof_list_clauses oc clauses =
      clause [] [] [] Nil ::
      List.map (fn {variables, side, premises, result} : Clauses.clause =>
        clause (variables @ [list]) (side :: Set result :: List.concat (List.map (fn t => [Set t, In (Ordered (t, v list), oc)]) premises))
          [v list] (Cons (result, v list))) clauses
    fun ProofLists clauses = Clauses.Least (proof_list_clauses Listed clauses)
  end
end;

functor ProofLists (structure Before : STAGE03 structure S : STAGE04 where type stage03 = Before.theorem
                    val definitions : Kernel.theorem list) =
struct
  structure M = Natural (structure Before = Before structure S = S val definitions = definitions)
  open Terms S M.H.Tools.Rules M Names M.H CodeNames QuantifierNames ProofNames
  val oc = v "pf.oc"                                       (* not the oc of the clauses for Stage01 *)
  val listed = I.assumed oc listed_clauses
  fun occurs (x, l) = In (Ordered (x, l), oc)
  val (x, y) = (v "x", v "y")

  (* ---- the laws of "occurs in" ---- *)
  fun by_listed (x, l) goal known proof =
    I.by_cases listed listed_clauses (Ordered (x, l)) goal (fn n => fn h =>
      let
        val [p', q', l'] = List.map v ["p'", "q'", "l'"]
        val other = if n = 0 then Cons (p', l') else Cons (q', l')
        val known = h :: code_set 6 [p', l'] :: code_set 6 [q', l'] :: known
        val e = by (pair_parts (x, l) (p', other) :: known) (And (Equal (x, p'), Equal (l, other)))
      in proof n (and_left e) (and_right e) known end)
  val not_in_nil =                                         (* x: x does not occur in the empty list *)
    close ["x"] (discharge (Set x) (by_listed (x, Nil) False [assume (Set x), code_set 5 []] (fn n => fn _ => fn e => fn known =>
      by (e :: codes_law "nil and cons" [v (if n = 0 then "p'" else "q'"), v "l'"] :: known) False)))
  val in_cons =                                            (* x, y, l: what occurs in cons (y, l) is y, or occurs in l *)
    let
      val sets = List.map Set [x, y, l]
      val known = code_set 6 [y, l] :: List.map assume sets
      val goal = Or (Equal (x, y), occurs (x, l))
      val th = by_listed (x, Cons (y, l)) goal known (fn n => fn e_x => fn e => fn known =>
        let
          val first = v (if n = 0 then "p'" else "q'")
          val parts = by (e :: codes_law "cons" [y, l, first, v "l'"] :: known) (And (Equal (y, first), Equal (l, v "l'")))
        in if n = 0 then by [Q.transitive e_x (Q.symmetric (and_left parts))] goal
           else by [Q.replace [e_x, and_right parts] (by known (occurs (v "p'", v "l'"))) (occurs (x, l))] goal end)
    in close ["x", "y", "l"] (given sets th) end
  fun first_in known (x, l) = by (closed_by listed 0 [x, l] :: code_set 6 [x, l] :: pair_set (x, Cons (x, l)) :: known) (occurs (x, Cons (x, l)))
  fun later_in known (x, y, l) =                           (* (occurs (x, l) -> occurs (x, cons (y, l))) *)
    by (closed_by listed 1 [x, y, l] :: code_set 6 [y, l] :: pair_set (x, Cons (y, l)) :: known) (Implies (occurs (x, l), occurs (x, Cons (y, l))))

  (* ---- the theorems for clauses, for variables c, d, oc in place of the classes ---- *)
  val [d, z, t, m, n] = List.map v ["pf.d", "pf.z", "pf.x", "pf.m", "pf.n"]
  val rest = v "pf.l"
  val here = v "pf.c"
  fun inside (l, n) = Forall ("pf.x", Implies (Set t, Implies (occurs (t, l), occurs (t, n))))
  fun laws clauses =
    let
      val lists = I.assumed d (proof_list_clauses oc clauses)
      val theorems = I.assumed here clauses
      val nil_in = by [closed_by lists 0 [], code_set 5 []] (In (Nil, d))
      fun clause_vars ({variables, ...} : Clauses.clause) = List.map v variables
      fun numbered xs = ListPair.zip (List.tabulate (List.length xs, fn i => i), xs)
      (* each part of a proof is a theorem *)
      val sound =
        let
          fun body z = Forall ("pf.x", Implies (Set t, Implies (occurs (t, z), In (t, here))))
          val property = ("pf.z", body z)
          val first = fn known => generalisation "pf.x" (by (values not_in_nil [t] :: known) (Implies (Set t, Implies (occurs (t, Nil), In (t, here)))))
          fun step (i, clause as {premises, result, ...} : Clauses.clause) = fn known =>
            let
              val known = set_from d rest :: known
              val holds = by known (body rest)
              val th = by (closed_by theorems i (clause_vars clause) :: List.map (fn t => values holds [t]) premises @ known) (In (result, here))
              val e = Equal (t, result)
              val same = discharge e (Q.replace [assume e] th (In (t, here)))
            in generalisation "pf.x" (by (same :: values in_cons [t, result, rest] :: values holds [t] :: known)
                 (Implies (Set t, Implies (occurs (t, Cons (result, rest)), In (t, here))))) end
        in #induction lists property (ListPair.mapEq (fn (goal, proof) => prove goal proof)
             (#goals lists property, first :: List.map step (numbered clauses))) end
      (* for two proofs l and m there is one in which all parts of both occur *)
      fun joined z =
        let fun both n = And (In (n, d), And (inside (z, n), inside (m, n)))
        in Forall ("pf.m", Implies (In (m, d), Exists ("pf.n", both n))) end
      fun join () =
        let
          val property = ("pf.z", joined z)
          fun result known z k th = witness (k, "pf.n", And (In (n, d), And (inside (z, n), inside (m, n)))) (by (th @ known) (And (In (k, d), And (inside (z, k), inside (m, k)))))
          fun first known = generalisation "pf.m" (discharge (In (m, d))
            (result (assume (In (m, d)) :: known) Nil m
              [generalisation "pf.x" (by (values not_in_nil [t] :: known) (Implies (Set t, Implies (occurs (t, Nil), occurs (t, m))))),
               generalisation "pf.x" (by known (Implies (Set t, Implies (occurs (t, m), occurs (t, m)))))]))
          fun step (i, clause as {premises, result = r, ...} : Clauses.clause) = fn known =>
            let
              val known = assume (In (m, d)) :: set_from d rest :: known
              val whole = Cons (r, rest)
              val some = by (values (by known (joined rest)) [m] :: known) (Exists ("pf.n", And (In (n, d), And (inside (rest, n), inside (m, n)))))
            in generalisation "pf.m" (discharge (In (m, d)) (take "pf.n" some (fn h =>
                 let
                   val known = h :: set_from d n :: known
                   val (left, right) = (by known (inside (rest, n)), by known (inside (m, n)))
                   val longer = Cons (r, n)
                   val sets = code_set 6 [r, n] :: code_set 6 [r, rest] :: known
                   val in_d = by (closed_by lists (i + 1) (clause_vars clause @ [n]) :: List.map (fn t => values left [t]) premises @ sets) (In (longer, d))
                   val e = Equal (t, r)
                   val same = discharge e (Q.replace [assume e] (first_in sets (r, n)) (occurs (t, longer)))
                   val sets = assume (Set t) :: sets
                   val later = later_in sets (t, r, n)
                   val one = generalisation "pf.x" (discharge (Set t) (by (same :: later :: values in_cons [t, r, rest] :: values left [t] :: sets)
                               (Implies (occurs (t, whole), occurs (t, longer)))))
                   val two = generalisation "pf.x" (discharge (Set t) (by (later :: values right [t] :: sets) (Implies (occurs (t, m), occurs (t, longer)))))
                 in result known whole longer [in_d, one, two] end))) end
        in #induction lists property (ListPair.mapEq (fn (goal, proof) => prove goal proof)
             (#goals lists property, first :: List.map step (numbered clauses))) end
      (* each theorem has a proof. A function, because it is slow and the checker does not need it *)
      fun complete () =
        let
          val join = join ()
          fun found z n = And (In (n, d), occurs (z, n))
          fun some z = Exists ("pf.n", found z n)
          val property = ("pf.z", some z)
          fun step (i, clause as {premises, result = r, ...} : Clauses.clause) = fn known =>
            let
              val sets = List.map (set_from here) premises
              (* a proof l in which all these formulas occur *)
              fun cover [] known proof = proof Nil (nil_in :: known)
                | cover [t] known proof = take "pf.n1" (by known (some t)) (fn h => proof (v "pf.n1") (h :: known))
                | cover (t :: ts) known proof =
                    let val name = "pf.n" ^ Int.toString (List.length ts + 1)
                        val k = v (name ^ ".both")
                    in cover ts known (fn l => fn known => take name (by known (some t)) (fn h =>
                         let
                           val known = h :: known
                           val both = by (values (values join [v name]) [l] :: known)
                                        (Exists ("pf.n", And (In (n, d), And (inside (v name, n), inside (l, n)))))
                         in take (name ^ ".both") both (fn h =>
                              let val one = values (by [h] (inside (v name, k))) [t]
                                  val others = List.map (fn t => values (by [h] (inside (l, k))) [t]) ts
                                  val known' = one :: others @ known
                              in proof k (and_left h :: List.map (fn t => by known' (occurs (t, k))) (t :: ts) @ known) end) end)) end
            in cover premises (sets @ known) (fn l => fn known =>
                 let
                   val known = set_from d l :: known
                   val known = code_set 6 [r, l] :: known
                   val in_d = by (closed_by lists (i + 1) (clause_vars clause @ [l]) :: known) (In (Cons (r, l), d))
                 in witness (Cons (r, l), "pf.n", found r n) (and_intro in_d (first_in known (r, l))) end) end
        in #induction theorems property (ListPair.mapEq (fn (goal, proof) => prove goal proof)
             (#goals theorems property, List.map step (numbered clauses))) end
    in {sound = sound, complete = complete} end

  (* (all x ((x in c) iff (x is a set, and there is a proof in which x occurs))), for c = Least clauses. The free variables of
     clauses stay free. No such variable, and no variable of a clause, has a name with a point *)
  fun proof_law (c, d, oc) =
    Forall ("pf.x", Iff (In (t, c), And (Set t, Exists ("pf.n", And (In (n, d), In (Ordered (t, n), oc))))))
  fun statement_for clauses = proof_law (Clauses.Least clauses, ProofNames.ProofLists clauses, Listed)
  fun has_proof clauses =
    let
      val {sound, complete, ...} = laws clauses
      val (known, known') = (assume (In (t, here)), assume (And (Set t, Exists ("pf.n", And (In (n, d), occurs (t, n))))))
      val one = by [values (complete ()) [t], known, set_from here t] (And (Set t, Exists ("pf.n", And (In (n, d), occurs (t, n)))))
      val two = take "pf.n" (and_right known') (fn h => by [values (values sound [n]) [t], h, known'] (In (t, here)))
      val th = by [discharge (statement known) one, discharge (statement known') two] (Iff (statement known, statement known'))
      val th = is (proof_law (here, d, oc)) (generalisation "pf.x" th)
      val th = List.foldl (fn (m, th) => with_class m th) th (List.map meaning
        [("pf.c", Clauses.Least clauses, clauses), ("pf.d", Clauses.Least (proof_list_clauses oc clauses), proof_list_clauses oc clauses),
         ("pf.oc", Listed, listed_clauses)])
    in is (statement_for clauses) th end
end;
