(* theory_chain/Stage00/workshop/named_proofs.ML: loaded directly after base_trees.ML. Each theorem that is
   made by BaseTrees.theorem or BaseTrees.instance is remembered with its origin. A proof term that uses an
   earlier theorem contains only its statement, a reference; the translator finds the origin here. *)
structure BaseTrees =
struct
  open BaseTrees
  datatype origin =
      Proved of sequent
    (* the earlier theorem with this statement, with formulas for its metavariables *)
    | Instance of BaseLanguage.form * (string * string list * BaseLanguage.form) list
  (* statements with their origins, the newest first *)
  val history : (BaseLanguage.form * origin) list ref = ref []
  fun note th origin = (history := (BasePedestal.concl th, origin) :: !history; th)
  fun theorem s = note (BaseTrees.theorem s) (Proved s)
  fun instance metas th =
    note (List.foldl (fn ((m, xs, p), th) => BasePedestal.inst_meta m xs p th) th metas) (Instance (BasePedestal.concl th, metas))
end;
