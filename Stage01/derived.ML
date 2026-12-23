(* theory_chain/Stage01/derived.ML: derived rules for the defined connectives, "exists" and
   other names of bound variables. Load after kernel.ML. Untrusted: every step is a step of the kernel.

   Each rule takes a fixed number of steps of the kernel, whatever the formulas are. So these features need no
   kernel of their own. It is a functor over STAGE01, so it also works with ToStage00.
   Below, G and D are the assumptions of the given theorems. A rule raises Fail if a premise has the wrong form;
   the conditions on variables are checked by the kernel. *)
functor Derived (S : STAGE01) =
struct
  local
    open Language S
    fun use a f = modus_ponens a f                        (* from p and (p -> q): q *)
    fun wrong rule = raise Fail (rule ^ ": a premise of another form")
  in
    (* from G |- p and D, p |- q: G, D |- q *)
    fun cut a b = use a (discharge (statement a) b)
    (* from G, (not p) |- _|_: G |- p *)
    fun contradiction p bot = use (discharge (Not p) bot) (stage00 (Kernel.double_negation p))
    (* from _|_: q *)
    fun anything q bot = contradiction q bot
    (* from p and (not p): _|_.   (not p) is proved with discharge p *)
    fun not_elim a na = use a na

    (* from p and q: (p and q) *)
    fun and_intro a b =
      let val h = Implies (statement a, Not (statement b)) in discharge h (use b (use a (assume h))) end
    fun and_left c =
      case statement c of
        Implies (Implies (p, Implies (q, False)), False) =>
          contradiction p (use (discharge p (anything (Not q) (use (assume p) (assume (Not p))))) c)
      | _ => wrong "and_left"
    fun and_right c =
      case statement c of
        Implies (Implies (p, Implies (q, False)), False) => contradiction q (use (discharge p (assume (Not q))) c)
      | _ => wrong "and_right"

    (* from p: (p or q).   from q: (p or q) *)
    fun or_left a q = let val np = Not (statement a) in discharge np (anything q (use a (assume np))) end
    fun or_right p b = discharge (Not p) b
    (* from (p or q) and G, p |- r and D, q |- r: r *)
    fun or_elim c a b =
      case (statement c, statement a) of
        (Implies (Implies (p, False), q), r) =>
          if statement b <> r then wrong "or_elim"
          else contradiction r (use (cut (use (discharge p (use a (assume (Not r)))) c) b) (assume (Not r)))
      | _ => wrong "or_elim"

    (* from (p -> q) and (q -> p): (p iff q), and back *)
    fun iff_intro pq qp = and_intro pq qp
    fun iff_left e = and_left e                           (* (p -> q) *)
    fun iff_right e = and_right e                         (* (q -> p) *)

    (* from (all x p): p[t/x], if t is free for x in p *)
    fun all_elim t a =
      case statement a of
        Forall (x, p) => use a (stage00 (Kernel.instantiation (t, x, p)))
      | _ => wrong "all_elim"
    (* from p[t/x]: (exists x p), if t is free for x in p *)
    fun exists_intro (t, x, p) a =
      let val h = Forall (x, Not p) in discharge h (use a (all_elim t (assume h))) end
    (* from (exists x p) and D, p |- r: r, if x is not free in r or in a formula of D *)
    fun exists_elim c b =
      case statement c of
        Implies (Forall (x, Implies (p, False)), False) =>
          let val r = statement b
          in contradiction r (use (generalisation x (discharge p (use b (assume (Not r))))) c) end
      | _ => wrong "exists_elim"

    (* Another name for a bound variable: ((all x p) -> (all y p[y/x])) and the other direction, if y is not free in
       (all x p) and y is free for x in p. Inside a larger formula: with these two, replace of Stage02. *)
    fun renaming y (x, p) =
      let
        fun one y (x, p) = let val h = Forall (x, p) in discharge h (generalisation y (all_elim y (assume h))) end
        val there = one y (x, p)
        val back = one x (y, substitute (y, x, p))
      in (there, back) end
  end
end;
