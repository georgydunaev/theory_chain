(* theory_chain/Stage00/workshop/hilbert.ML: proofs inside a coded logic with weakening, frege and modus ponens.
   Load after inductive.ML. Untrusted.

   A step (u, th) is the code u of a formula and a sequent th: "u is provable". An open proof may use numbered
   assumptions; lam removes one of them, as in the proof of the deduction theorem. *)
structure Hilbert =
struct
  local
    open BaseLanguage BaseInference Inductive
    structure D = BaseTrees
  in
    type step = code * D.sequent
    datatype proof = Step of step | Assumed of int * code | Ap of proof * proof
    fun Mp f a = Ap (f, a)

    (* provable: the relation "is provable"; formulas: the relation "is a formula"; facts: about the names *)
    fun logic (provable : relation) (formulas : relation) facts =
      let
        val fm = form formulas facts
        fun is_provable u = holds provable [] [code u]
        fun axiom name parts u : step = (u, mps (use_rule provable name [] (List.map code parts)) (List.map fm parts))
        fun k p q = axiom "weakening" [p, q] (To (p, To (q, p)))
        fun s p q r = axiom "frege" [p, q, r] (To (To (p, To (q, r)), To (To (p, q), To (p, r))))
        fun mp ((f, thf) : step) ((a, tha) : step) : step =
          case f of
            To (p, q) => if p = a then (q, mps (use_rule provable "mp" [] [code p, code q]) [fm p, fm q, tha, thf])
                         else raise BASE "Hilbert.mp: another premise"
          | _ => raise BASE "Hilbert.mp: not an implication"
        fun says a = case a of
            Step (u, _) => u | Assumed (_, u) => u
          | Ap (f, _) => (case says f of To (_, q) => q | _ => raise BASE "Hilbert.says")
        fun uses n a = case a of Step _ => false | Assumed (m, _) => m = n | Ap (f, x) => uses n f orelse uses n x
        fun lam (n, p) a =
          if not (uses n a) then Ap (Step (k (says a) p), a)
          else case a of
            Ap (f, x) => (case says f of
                To (q, r) => Ap (Ap (Step (s p q r), lam (n, p) f), lam (n, p) x) | _ => raise BASE "Hilbert.lam")
          | _ => let val pp = To (p, p) in Ap (Ap (Step (s p pp p), Step (k p pp)), Step (k p p)) end
        fun run a : step = case a of
            Step s => s | Ap (f, x) => mp (run f) (run x) | Assumed _ => raise BASE "Hilbert.run: an assumption is left"
        (* a fact: u is provable *)
        fun given u = Step (u, find_fact facts (is_provable u))
      in {fm = fm, is_provable = is_provable, k = k, s = s, mp = mp, lam = lam, run = run, given = given,
          identity = fn p => run (lam (1, p) (Assumed (1, p)))} end
  end
end;
