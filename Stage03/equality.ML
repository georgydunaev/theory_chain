(* theory_chain/Stage03/equality.ML: the symbol "=" and its rules. Load after kernel.ML and ../Stage01/derived.ML.
   Untrusted: every step is a step of the kernel.

   (x = y) is the defined name Defined ("=", [x, y]) for "x and y have the same elements". In the rules, G and D are the
   assumptions of the given theorems. *)
structure Equality =
struct
  local open Language in
    fun Equal (x, y) = Defined ("=", [x, y])
    (* (all x (all y ((x = y) iff (all k ((k in x) iff (k in y)))))) *)
    val definition = Kernel.define ("=", ["x", "y"], Same ("x", "y"))
  end
end;

(* definitions: the theorems that Kernel.define gave for the names in which something will be exchanged *)
functor EqualityRules (structure S : STAGE03 val definitions : Kernel.theorem list) =
struct
  local
    open Language S Equality
    structure R = Derived (S)
    fun use a f = modus_ponens a f
    fun variables p =
      case p of
        False => [] | In (a, b) => [a, b] | Implies (p, q) => variables p @ variables q
      | Forall (x, p) => x :: variables p | Defined (_, xs) => xs
    fun new_variables 0 _ = []
      | new_variables n xs = let val x = other_than xs in x :: new_variables (n - 1) (x :: xs) end
    fun follow p one two = discharge p (use (use (assume p) one) two)          (* from (p -> q), (q -> r): (p -> r) *)
    fun same k (x, y) = Forall (k, Iff (In (k, x), In (k, y)))

    (* (k, there, back): ((x = y) -> (all k ...)) and ((all k ...) -> (x = y)), with a new variable k. The definition is
       used for new variables first, so that x and y may be any variables. *)
    fun unfold (x, y) =
      let
        val (k, a, b) = case new_variables 3 (x :: y :: variables (statement (stage00 definition))) of
            [k, a, b] => (k, a, b) | _ => raise Fail "unfold"
        val both = R.all_elim b (R.all_elim a (stage00 definition))
        val (there, back) = case Same ("x", "y") of
            Forall (m, _) => R.renaming k (m, Iff (In (m, a), In (m, b))) | _ => raise Fail "unfold"
        fun at_x_y th = R.all_elim y (R.all_elim x (generalisation a (generalisation b th)))
      in (k, at_x_y (follow (Equal (a, b)) (R.iff_left both) there), at_x_y (follow (same k (a, b)) back (R.iff_right both))) end
    fun sides e = case statement e of Defined ("=", [x, y]) => (x, y) | _ => raise Fail "equality: a premise of another form"
  in
    (* (x = x) *)
    fun reflexive x =
      let val (k, _, back) = unfold (x, x)
          val p = In (k, x)
          val itself = discharge p (assume p)
      in use (generalisation k (R.iff_intro itself itself)) back end
    (* from (all k ((k in x) iff (k in y))): (x = y), for any k other than x and y *)
    fun from_elements e =
      case statement e of
        Forall (n, Implies (Implies (Implies (In (_, x), In (_, y)), _), _)) =>
          let val (k, _, back) = unfold (x, y)
              val elements = Forall (n, Iff (In (n, x), In (n, y)))
              val _ = if n = x orelse n = y orelse statement e <> elements then raise Fail "from_elements: a premise of another form" else ()
          in use e (discharge elements (use (generalisation k (R.all_elim k (assume elements))) back)) end
      | _ => raise Fail "from_elements: a premise of another form"
    (* from (x = y): (y = x) *)
    fun symmetric e =
      let
        val (x, y) = sides e
        val h = Equal (x, y)
        val (k, there, _) = unfold (x, y)
        val both = R.all_elim k (use (assume h) there)
        val turned = generalisation k (R.iff_intro (R.iff_right both) (R.iff_left both))      (* k is not free in h *)
        val (k', _, back) = unfold (y, x)
        val _ = if k = k' then () else raise Fail "symmetric"
      in use e (discharge h (use turned back)) end

    (* From G |- (x = y): G |- (p -> p'), if p' is p with some free occurrences of x replaced by y, none of them inside
       (all x ...) or (all y ...). Here also in defined names. *)
    fun exchange e (p, p') =
      let
        val (x, y) = sides e
        val h = Equal (x, y)
        val (k, there, _) = unfold (x, y)
        val opened = use (assume h) there
        (* (p, p') with f for each pair of atoms *)
        fun atoms f (p, p') =
          case (p, p') of
            (Implies (q, r), Implies (q', r')) => Implies (atoms f (q, q'), atoms f (r, r'))
          | (Forall (n, q), Forall (_, q')) => Forall (n, atoms f (q, q'))
          | _ => f (p, p')
        fun names (p, p') found =
          case (p, p') of
            (Implies (q, r), Implies (q', r')) => names (q, q') (names (r, r') found)
          | (Forall (_, q), Forall (_, q')) => names (q, q') found
          | (Defined _, Defined _) => if p = p' orelse List.exists (fn a => a = (p, p')) found then found else (p, p') :: found
          | _ => found
        val changed = names (p, p') []
        val first = atoms (fn (Defined d, _) => Defined d | (_, q) => q) (p, p')
        fun one ((d, d'), (q, th)) =         (* th: (p -> q) *)
          let
            (* q has d where p' has d'. Another pair of atoms may have d too: it is left alone *)
            val q' = atoms (fn (a, a') => if a = d andalso a' = d' then d' else a) (q, p')
          in (q', follow p th (replace (in_name (d, d')) (in_name_back (d, d')) (q, q'))) end
        and in_name (d, d') = use (assume h) (name_law (d, d'))
        and in_name_back (d, d') = use (symmetric (assume h)) (name_law (d', d))
        val (last, th) = List.foldl one (first, use opened (equal (k, x, y) (p, first))) changed
        val _ = if last = p' then () else raise Fail "exchange: the second formula does not come from the first one"
      in use e (discharge h th) end

    (* ((x = y) -> (d(..., x, ...) -> d(..., y, ...))). It is proved for new variables u, u' and one new variable for each
       other parameter. So no quantifier in the definition has them. The definition may use other names. *)
    and name_law (Defined (d, xs), Defined (d', ys)) =
          let
            val _ = if d = d' andalso List.length xs = List.length ys then () else raise Fail "exchange: another name"
            fun is_definition th =
              let fun inside (Forall (_, p)) = inside p
                    | inside p = (case p of
                        Implies (Implies (Implies (Defined (e, zs), _), _), _) => e = d andalso List.length zs = List.length xs | _ => false)
              in inside (Kernel.statement th) end
            val law = case List.find is_definition (definition :: definitions) of
                SOME th => stage00 th | NONE => raise Fail ("exchange: the definition of " ^ d ^ " is not given")
            val (x, y) = case List.find (fn (a, b) => a <> b) (ListPair.zip (xs, ys)) of
                SOME pair => pair | NONE => raise Fail "exchange: nothing is replaced"
            val (u, u', others) = case new_variables (List.length xs + 2) (xs @ ys @ variables (statement law)) of
                u :: u' :: others => (u, u', others) | _ => raise Fail "name_law"
            fun parameters v = ListPair.map (fn ((a, b), other) => if a = b then other else v) (ListPair.zip (xs, ys), others)
            fun at zs = List.foldl (fn (z, th) => R.all_elim z th) law zs
            val (old, new) = (at (parameters u), at (parameters u'))
            fun right th = case statement (R.iff_left th) of Implies (_, p) => p | _ => raise Fail "name_law"
            val h = Equal (u, u')
            val middle = exchange (assume h) (right old, right new)
            val th = discharge h (follow (Defined (d, parameters u)) (R.iff_left old)
                       (follow (right old) middle (R.iff_right new)))
            val values = (u, x) :: (u', y) :: ListPair.zip (others, xs)
            val th = List.foldl (fn ((z, _), th) => generalisation z th) th values
          in List.foldr (fn ((_, a), th) => R.all_elim a th) th values end
      | name_law _ = raise Fail "exchange: not a defined name"

    (* from G |- (x = y) and D |- p: G, D |- p', for the same p' as above *)
    fun leibniz e a p' = use a (exchange e (statement a, p'))
    (* from G |- (x = y) and D |- (y = z): G, D |- (x = z) *)
    fun transitive one two =
      let val ((x, y), (y', z)) = (sides one, sides two)
      in if y = y' then leibniz two one (Equal (x, z)) else raise Fail "transitive: another variable in the middle" end
  end
end;
