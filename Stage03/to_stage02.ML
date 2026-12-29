(* theory_chain/Stage03/to_stage02.ML: proofs in Stage03 as proofs in Stage02. Load after kernel.ML,
   ../Stage01/derived.ML and ../Stage02/to_stage01.ML. Untrusted: the result is a theorem of the kernel S.

   ToStage02 (S) has the rules of Stage03, built from those of S. With S = Stage02 it gives theorems of Stage02; with
   S = ToStage01 (ToStage00) it goes on to Stage00. The proof follows Lemmas 1, 2 and 3 of THEOREM.md. *)
functor ToStage02 (S : STAGE02) : STAGE03 where type theorem = S.theorem =
struct
  open Language S
  local
    structure R = Derived (S)
    structure Steps = Steps (S)
    open Steps
    fun same k (x, y) = Forall (k, Iff (In (k, x), In (k, y)))
    (* n variables that are not in xs *)
    fun new_variables 0 _ = []
      | new_variables n xs = let val x = other_than xs in x :: new_variables (n - 1) (x :: xs) end

    (* ((x = y) -> ((x in z) -> (y in z))), with the bound variable k. The variables of the axiom are first replaced by
       new ones, so that x, y, z may be any variables. *)
    fun extensional k (x, y, z) =
      let
        val axiom = stage00 Kernel.extensionality
        val m = other_than ["a", "b"]                       (* the bound variable of its (a = b) *)
        val (a, b, c) = case new_variables 3 [x, y, z, k, "a", "b", "c", m] of [a, b, c] => (a, b, c) | _ => raise Fail "extensional"
        val e = same k (a, b)
        val with_m = generalisation m (R.all_elim m (assume e))
        val th = discharge e (R.all_elim c (use with_m (R.all_elim b (R.all_elim a axiom))))
      in R.all_elim z (R.all_elim y (R.all_elim x (generalisation a (generalisation b (generalisation c th))))) end
  in
    fun equal (k, x, y) (p, p') =
      let
        val _ = if k = x orelse k = y then raise Fail "equal: the bound variable is one of the two classes" else ()
        val e = same k (x, y)
        val given = assume e
        (* Lemma 1: (c in x) -> (c in y), and back *)
        fun elements c = let val both = R.all_elim c given in (R.iff_left both, R.iff_right both) end
        (* Lemma 2: (x in c) -> (y in c), and back *)
        fun classes c =
          let val (there, back) = elements k
          in (use given (extensional k (x, y, c)), use (generalisation k (R.iff_intro back there)) (extensional k (y, x, c))) end
        fun itself p = let val th = discharge p (assume p) in (th, th) end
        fun follow p one two = discharge p (use (use (assume p) one) two)
        (* Lemma 3: (p -> p') and (p' -> p) *)
        fun both (p, p') =
          if p = p' then itself p else
          case (p, p') of
            (In (a, b), In (a', b')) =>
              let
                fun change atom table (a, a') =
                  if a = a' then itself (atom a) else if a = x andalso a' = y then table
                  else raise Fail "equal: an exchange of other variables"
                val (one, one') = change (fn n => In (n, b)) (classes b) (a, a')
                val (two, two') = change (fn n => In (a', n)) (elements a') (b, b')
              in (follow p one two, follow p' two' one') end
          | (Implies (q, r), Implies (q', r')) =>
              let val ((q1, q2), (r1, r2)) = (both (q, q'), both (r, r'))
              in (compose (q, q', q2) (r, r1), compose (q', q, q1) (r', r2)) end
          | (Forall (n, q), Forall (n', q')) =>
              if n <> n' orelse n = x orelse n = y then raise Fail "equal: a quantifier over one of the two classes"
              else let val (q1, q2) = both (q, q') in (quantified n q q1, quantified n q' q2) end
          | _ => raise Fail "equal: the second formula does not come from the first one by an allowed exchange"
      in discharge e (#1 (both (p, p'))) end
  end
end;
