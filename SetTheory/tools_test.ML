(* theory_chain/SetTheory/tools_test.ML: a symbol does not catch the variables of the terms that are put into it. Load after tools.ML
   and ../Stage01/kernel_test.ML (check, finish). *)
val _ =
  let
    open Terms
    val (x, y, v0) = (Variable "x", Variable "y", Variable "v0")
    (* {test.z | {v0 | v0 = x} in test.z}: here v0 is bound, inside a name with a point *)
    fun body x' = Class ("test.z", In (Class ("v0", Defined ("=", [Variable "v0", x'])), Variable "test.z"))
    val made = Symbols.symbol "test" ["x"] (body x)
    fun is_right t = case made [t] of
        Class (_, In (Class (z, Defined ("=", [z', t'])), _)) => z' = Variable z andalso t' = t andalso not (free_in_term z t)
      | _ => false
  in
    check "a symbol with x" (is_right x);
    check "a symbol with v0" (is_right v0);
    check "a symbol with v0: the same term if v0 comes later" (made [v0] = substitute_in_term (v0, "y", made [y]));
    check "a bound variable of the symbol is refused" ((made [Variable "test.1"]; false) handle Fail _ => true)
  end;
val _ = finish ();
