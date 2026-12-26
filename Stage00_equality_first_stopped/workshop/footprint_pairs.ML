(* theory_chain/Stage00/workshop/footprint_pairs.ML: only for FOOTPRINT=1, after base_pairs.ML. "{a, b} is a
   set" and "the empty class is a set" are theorems of BASE; here they count as principles of their own,
   and the theorems about pairs are derived from them again. So the report shows what else is used. *)
structure BasePairs =
struct
  local
    open BaseLanguage
    structure D = BaseTrees
    val (a, b, c, d) = (v "a", v "b", v "c", v "d")
    fun named name th = D.of_thm (BasePedestal.principle name (D.theorem th))
    fun discharge th = List.foldl (fn (p, th) => D.impE th p) th
  in
    open BasePairs
    val upair_set = named "pairing" BasePairs.upair_set
    val empty_is_set = named "empty_set" BasePairs.empty_is_set
    fun up s t hs ht = discharge (at [s, t] upair_set) [hs, ht]
    val singleton_set = D.allI "x" (D.impI (set (v "x")) (up (v "x") (v "x") (D.assume (set (v "x"))) (D.assume (set (v "x")))))
    val pair_set =
      let val (ha, hb) = (D.assume (set a), D.assume (set b))
      in D.allI "a" (D.allI "b" (D.impI (set a) (D.impI (set b) (up (singleton a) (upair a b) (up a a ha ha) (up a b ha hb))))) end
    val pair_inj =
      let
        val s = [set a, set b, set c, set d]
        val (ha, hb, hc, hd) = case List.map D.assume s of [p, q, r, t] => (p, q, r, t) | _ => raise Empty
        val h = eq (pair a b) (pair c d)
        val th = discharge (at [a, b, c, d] pair_inj_if_sets)
                   [ha, hb, hc, hd, up a a ha ha, up a b ha hb, up c c hc hc, up c d hc hd, D.assume h]
      in List.foldr (fn (x, th) => D.allI x th) (List.foldr (fn (p, th) => D.impI p th) th (s @ [h])) ["a", "b", "c", "d"] end
  end
end;
