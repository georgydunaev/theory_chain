(* theory_chain/Stage00/workshop/named_proofs.ML: loaded directly after base_trees.ML. Each theorem that is
   proved by BaseTrees.theorem is remembered with its proof term. A proof term that uses an earlier theorem
   contains only its statement, a reference; the translator finds the proof here. *)
structure BaseTrees =
struct
  open BaseTrees
  val proofs : (BaseLanguage.form * sequent) list ref = ref []
  (* (statement, earlier theorem, metavariables): the statement is the earlier theorem with these formulas *)
  val instances : (BaseLanguage.form * BaseLanguage.form * (string * string list * BaseLanguage.form) list) list ref = ref []
  fun instance metas th =
    let val result = List.foldl (fn ((m, xs, p), th) => BasePedestal.inst_meta m xs p th) th metas
    in (instances := (BasePedestal.concl result, BasePedestal.concl th, metas) :: !instances; result) end
  fun theorem s =
    let val th = BaseTrees.theorem s
    in (proofs := (BasePedestal.concl th, s) :: !proofs; th) end
end;
