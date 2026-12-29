(* theory_chain/SetTheory/sums.ML: equations between sums of products, proved by a program. In Stage04. Load after arithmetic.ML.
   Untrusted: each step is made by S.

   Each term from 0, 1, + and * is brought to the form m1 + (m2 + ... + 0), where each m is a product a1 * (a2 * ... * 1) of other
   terms, in a fixed order. Two terms with the same form are equal. *)
infix 6 ++;
infix 7 **;
signature SUMS =
sig
  type theorem
  (* N t: the term t, not divided further; Inc e: e + 1 *)
  datatype expression = N of Terms.term | Zero | One | Inc of expression | ++ of expression * expression | ** of expression * expression
  val term_of : expression -> Terms.term
  (* known: theorems (element t), for each N t *)
  val number_in : theorem list -> expression -> theorem                                   (* (element e) *)
  val equation : theorem list -> expression * expression -> theorem                       (* (e = e') *)
end;

(* For the elements t of some kind, (element t). An element is given as (t, the theorem (element t)), and a law is a function from
   a list of elements to a theorem about them. after: for Inc, x + 1. Each law is for its elements in the order x, y, z *)
functor SumLaws (structure Before : STAGE03 structure S : STAGE04 where type stage03 = Before.theorem
                 val definitions : Kernel.theorem list
                 val element : Terms.term -> Terms.formula
                 val plus : Terms.term * Terms.term -> Terms.term
                 val times : Terms.term * Terms.term -> Terms.term
                 val zero' : Terms.term * S.theorem
                 val one' : Terms.term * S.theorem
                 val after : Terms.term -> Terms.term
                 val after_in : (Terms.term * S.theorem) list -> S.theorem
                 val after_is_sum : (Terms.term * S.theorem) list -> S.theorem             (* after x = x + 1 *)
                 val pn : (Terms.term * S.theorem) list -> S.theorem                       (* element (x + y) *)
                 val p0 : (Terms.term * S.theorem) list -> S.theorem                       (* x + 0 = x *)
                 val p_commute : (Terms.term * S.theorem) list -> S.theorem                (* x + y = y + x *)
                 val p_associate : (Terms.term * S.theorem) list -> S.theorem              (* (x + y) + z = x + (y + z) *)
                 val tn : (Terms.term * S.theorem) list -> S.theorem                       (* element (x * y) *)
                 val t0 : (Terms.term * S.theorem) list -> S.theorem                       (* x * 0 = 0 *)
                 val times_one : (Terms.term * S.theorem) list -> S.theorem                (* x * 1 = x *)
                 val t_commute : (Terms.term * S.theorem) list -> S.theorem                (* x * y = y * x *)
                 val t_associate : (Terms.term * S.theorem) list -> S.theorem              (* (x * y) * z = x * (y * z) *)
                 val distribute : (Terms.term * S.theorem) list -> S.theorem)              (* x * (y + z) = x * y + x * z *)
  : SUMS where type theorem = S.theorem =
struct
  structure Tools = Tools (structure Before = Before structure S = S val definitions = definitions)
  open Terms S Tools.Rules Tools
  type theorem = S.theorem
  val [x, y, z] = List.map Variable ["x", "y", "z"]
  val turned = Q.symmetric
  (* th with the names of bound variables of p; and the same for the premise of a rule, and for the terms in the middle *)
  fun is p th = if statement th = p then th else Q.replace [] th p
  val use = fn h => fn th => case statement th of Implies (p, _) => use (is p h) th | _ => use h th
  fun follow (th :: ths) = List.foldl (fn (next, th) => case (statement th, statement next) of
        (Defined ("=", [_, t]), Defined ("=", [_, t'])) => Q.transitive th (is (Equal (t, t')) next)
      | _ => raise Fail "follow") th ths
    | follow [] = raise Fail "follow"
  fun law th ts = List.foldl (fn ((t, t_in), th) => use t_in th) (values th (List.map #1 ts)) ts
  val (zero, one) = (#1 zero', #1 one')
  fun next (t, t_in) = (after t, after_in [(t, t_in)])
  fun sum (s, t) = (plus (#1 s, #1 t), pn [s, t])
  fun product (s, t) = (times (#1 s, #1 t), tn [s, t])
  val [x', y', z'] = List.map (fn t => (t, assume (element t))) [x, y, z]
  fun closed names th = List.foldr (fn (x, th) => generalisation x (discharge (element (Variable x)) th)) th names
  (* laws of one operation: r o (s o t) = s o (r o t), and (r o s) o t = r o (s o t) *)
  fun exchange (f, commute, associate) = closed ["x", "y", "z"] (follow
    [turned (associate [x', y', z']), Q.equal [commute [x', y']] (f (f (x, y), z), f (f (y, x), z)), associate [y', x', z']])
  val exchange_sum = law (exchange (plus, p_commute, p_associate))
  val exchange_product = law (exchange (times, t_commute, t_associate))
  val add_zero_left = law (closed ["x"] (follow [p_commute [zero', x'], p0 [x']]))                        (* 0 + x = x *)
  val zero_times_left = law (closed ["x"] (follow [t_commute [zero', x'], t0 [x']]))                      (* 0 * x = 0 *)
  val one_times = law (closed ["x"] (follow [t_commute [one', x'], times_one [x']]))                     (* 1 * x = x *)
  val distribute_right = law (closed ["x", "y", "z"] (follow [t_commute [sum (x', y'), z'], distribute [z', x', y'],
    Q.equal [t_commute [z', x'], t_commute [z', y']] (plus (times (z, x), times (z, y)), plus (times (x, z), times (y, z)))]))

  (* equal terms in the place of others. f: plus or times. The four terms are variables here, so this is proved only once.
     Their names must not occur in plus and times *)
  fun congruence f =
    let val names = ["one.s", "one.s'", "one.t", "one.t'"]
        val [s, s', t, t'] = List.map Variable names
    in close names (given [Equal (s, s'), Equal (t, t')]
         (Q.equal [assume (Equal (s, s')), assume (Equal (t, t'))] (f (s, t), f (s', t')))) end
  val (plus_congruence, times_congruence) = (congruence plus, congruence times)
  fun sides e = case statement e of Defined ("=", [s, t]) => (s, t) | _ => raise Fail "sides"
  fun congruent th (e, e') = let val ((s, s'), (t, t')) = (sides e, sides e') in use e' (use e (values th [s, s', t, t'])) end
  fun in_sum es = congruent plus_congruence es
  fun in_product es = congruent times_congruence es
  val same = Q.reflexive

  (* a product is a list of numbers of atoms, a sum is a list of products, both in order. atom i: the i-th atom *)
  fun form atoms =
    let
      fun atom i = List.nth (atoms, i)
      fun product_term is = List.foldr (fn (i, t) => product (atom i, t)) one' is
      fun sum_term ms = List.foldr (fn (m, t) => sum (product_term m, t)) zero' ms
      fun before_it (is, js) = List.collate Int.compare (is, js) <> GREATER
      (* each function gives the new list and the equation *)
      (* atom i * product *)
      fun put_atom (i, []) = ([i], same (times (#1 (atom i), one)))
        | put_atom (i, j :: js) =
            if i <= j then (i :: j :: js, same (times (#1 (atom i), #1 (product_term (j :: js)))))
            else let val (ks, e) = put_atom (i, js)
                 in (j :: ks, follow [exchange_product [atom i, atom j, product_term js], in_product (same (#1 (atom j)), e)]) end
      fun multiply ([], js) = (js, one_times [product_term js])
        | multiply (i :: is, js) =
            let val (ks, e) = multiply (is, js)
                val (ls, e') = put_atom (i, ks)
            in (ls, follow [t_associate [atom i, product_term is, product_term js], in_product (same (#1 (atom i)), e), e']) end
      (* product + sum *)
      fun put_product (m, []) = ([m], same (plus (#1 (product_term m), zero)))
        | put_product (m, n :: ns) =
            if before_it (m, n) then (m :: n :: ns, same (plus (#1 (product_term m), #1 (sum_term (n :: ns)))))
            else let val (ks, e) = put_product (m, ns)
                 in (n :: ks, follow [exchange_sum [product_term m, product_term n, sum_term ns], in_sum (same (#1 (product_term n)), e)]) end
      fun add ([], ns) = (ns, add_zero_left [sum_term ns])
        | add (m :: ms, ns) =
            let val (ks, e) = add (ms, ns)
                val (ls, e') = put_product (m, ks)
            in (ls, follow [p_associate [product_term m, sum_term ms, sum_term ns], in_sum (same (#1 (product_term m)), e), e']) end
      fun one_by_all (m, []) = ([], t0 [product_term m])
        | one_by_all (m, n :: ns) =
            let val ((k, e), (ks, e')) = (multiply (m, n), one_by_all (m, ns))
                val (ls, e'') = put_product (k, ks)
            in (ls, follow [distribute [product_term m, product_term n, sum_term ns], in_sum (e, e'), e'']) end
      fun all_by_all ([], ns) = ([], zero_times_left [sum_term ns])
        | all_by_all (m :: ms, ns) =
            let val ((ks, e), (ls, e')) = (one_by_all (m, ns), all_by_all (ms, ns))
                val (js, e'') = add (ks, ls)
            in (js, follow [distribute_right [product_term m, sum_term ms, sum_term ns], in_sum (e, e'), e'']) end
    in {add = add, multiply = all_by_all,
        (* x = x * 1 + 0 *)
        single = fn i => ([[i]], follow [turned (times_one [atom i]), turned (p0 [product_term [i]])]),
        one = ([[]], turned (p0 [one']))} end

  datatype expression = N of term | Zero | One | Inc of expression | ++ of expression * expression | ** of expression * expression
  fun term_of e = case e of
      N t => t | Zero => zero | One => one | Inc e => after (term_of e)
    | op ++ (e, e') => plus (term_of e, term_of e') | op ** (e, e') => times (term_of e, term_of e')
  (* e as such a pair (t, the theorem that it is a number) *)
  fun number_of known e = case e of
      N t => (case List.find (fn th => statement th = element t) known of
                SOME th => (t, th) | NONE => raise Fail "sums: nothing is known about a part")
    | Zero => zero' | One => one' | Inc e => next (number_of known e)
    | op ++ (e, e') => sum (number_of known e, number_of known e') | op ** (e, e') => product (number_of known e, number_of known e')
  fun number_in known e = #2 (number_of known e)
  fun atoms_of e = case e of
      N t => [t] | Zero => [] | One => [] | Inc e => atoms_of e | op ++ (e, e') => atoms_of e @ atoms_of e' | op ** (e, e') => atoms_of e @ atoms_of e'
  fun equation known (e, e') =
    let
      val atoms = List.foldr (fn (t, ts) => if List.exists (fn s => s = t) ts then ts else t :: ts) [] (atoms_of e @ atoms_of e')
      val {add, multiply, single, one} = form (List.map (number_of known o N) atoms)
      fun place t = let fun find (i, s :: ss) = if s = t then i else find (i + 1, ss) | find _ = raise Fail "sums" in find (0, atoms) end
      fun combine f add (e, e') =
        let val ((ms, th), (ns, th')) = (simple e, simple e')
            val (ks, th'') = add (ms, ns)
        in (ks, follow [f (th, th'), th'']) end
      and simple e = case e of
          N t => single (place t)
        | Zero => ([], same zero)
        | One => one
        | Inc e =>
            let val ((ms, th), (ns, th')) = (simple e, one)
                val (ks, th'') = add (ms, ns)
            in (ks, follow [after_is_sum [number_of known e], in_sum (th, th'), th'']) end
        | op ++ es => combine in_sum add es
        | op ** es => combine in_product multiply es
      val ((ms, th), (ns, th')) = (simple e, simple e')
    in if ms = ns then is (Equal (term_of e, term_of e')) (follow [th, turned th']) else raise Fail "sums: the two sides are different" end
end;

(* Natural numbers. As in arithmetic.ML there are variables p and q in place of addition and multiplication *)
functor Sums (structure Before : STAGE03 structure S : STAGE04 where type stage03 = Before.theorem
              val definitions : Kernel.theorem list) : SUMS where type theorem = S.theorem =
struct
  structure A = Arithmetic (structure Before = Before structure S = S val definitions = definitions)
  structure Tools = Tools (structure Before = Before structure S = S val definitions = definitions)
  open Terms S Tools.Rules Tools Names NumberNames ArithmeticNames
  val [p, q, x] = List.map Variable ["p", "q", "x"]
  val follow = A.follow
  fun law th ts = List.foldl (fn ((t, t_in), th) => use t_in th) (values th (List.map #1 ts)) ts
  val [[p0, pa, pn], [_, p_commute, p_associate], [t0, ta, tn], [t_commute, distribute, t_associate]] =
    List.map (List.map (law o assume)) [additions p, plus_laws p, multiplications p q, times_laws p q]
  fun plus (s, t) = At p (s, t)
  fun times (s, t) = At q (s, t)
  val zero' = (zero, A.zero_is_number)
  val after_in = law A.after_is_number
  val one' = (After zero, after_in [zero'])
  val x' = (x, assume (number x))
  fun closed th = law (generalisation "x" (discharge (number x) th))
  val times_one = closed (follow                                                           
    [ta [x', zero'], Q.equal [t0 [x']] (plus (times (x, zero), x), plus (zero, x)),
     follow [p_commute [zero', x'], p0 [x']]])
  val after_is_sum = closed (Q.symmetric (follow [pa [x', zero'], A.in_after (p0 [x'])]))
  structure Equations = SumLaws (structure Before = Before structure S = S val definitions = definitions
    val element = number val plus = plus val times = times val zero' = zero' val one' = one' val after = After val after_in = after_in
    val after_is_sum = after_is_sum val pn = pn val p0 = p0 val p_commute = p_commute val p_associate = p_associate val tn = tn
    val t0 = t0 val times_one = times_one val t_commute = t_commute val t_associate = t_associate val distribute = distribute)
  open Equations
end;
