(* theory_chain/Stage02/without_definitions.ML: proofs in Stage00 with defined names as proofs without them. Load after
   to_stage01.ML and ../Stage01/derived.ML. Untrusted: the result is a theorem of the kernel of Stage00.

   WithoutDefinitions has the operations of the kernel of Stage00, so a proof that is written as a functor over KERNEL
   runs in both. Here a theorem is a formula, and a theorem of the kernel: its translation. define gives nothing to the
   kernel. It finds a template and proves that the definition is true for it. See "Defined names with parameters" in
   ../Stage00/DEFINITIONS.md. The variables that begin with "#" are kept for the templates: a formula with one is refused. *)
structure WithoutDefinitions :
sig
  include KERNEL
  val translation : Language.formula -> Language.formula      (* refuses a name that is not defined *)
  val result : theorem -> Kernel.theorem                      (* the translation of the statement *)
end =
struct
  open Language
  type theorem = {statement : formula, result : Kernel.theorem}
  fun statement (a : theorem) = #statement a
  fun result (a : theorem) = #result a

  (* ---- templates and the translation ---- *)
  type definition = {name : string, parameters : variable list, formula : formula, template : formula}
  val table : definition list ref = ref []
  fun definitions () = List.rev (List.map (fn {name, parameters, formula, ...} => (name, parameters, formula)) (!table))
  fun definition d = List.find (fn {name, ...} : definition => name = d) (!table)
  fun user x = if String.isPrefix "#" x then raise Fail (x ^ " is a variable of the templates") else x

  (* the template with a variable for each parameter, all at once. No quantifier of a template has such a variable *)
  fun instance pairs p =
    let fun value x = case List.find (fn (y, _) => y = x) pairs of SOME (_, a) => a | NONE => x in
      case p of
        False => False
      | In (a, b) => In (value a, value b)
      | Implies (p, q) => Implies (instance pairs p, instance pairs q)
      | Forall (x, p) => Forall (x, instance pairs p)
      | Defined _ => raise Fail "instance: a name in a template"
    end
  fun translation p =
    case p of
      False => False
    | In (a, b) => In (user a, user b)
    | Implies (p, q) => Implies (translation p, translation q)
    | Forall (x, p) => Forall (user x, translation p)
    | Defined (d, xs) =>
        (case definition d of
           NONE => raise Fail ("translation: " ^ d ^ " is not defined")
         | SOME {parameters, template, ...} =>
             if List.length parameters = List.length xs then instance (ListPair.zip (parameters, List.map user xs)) template
             else raise Fail ("translation: " ^ d ^ " with a wrong number of variables"))

  (* ---- axioms and rules: the same step for the formula and for its translation ---- *)
  fun theorem p th : theorem =
    if translation p = Kernel.statement th then {statement = p, result = th}
    else raise Fail "WithoutDefinitions: the result is not the translation"
  fun both axiom th = theorem (Kernel.statement axiom) th
  fun weakening (p, q) = both (Kernel.weakening (p, q)) (Kernel.weakening (translation p, translation q))
  fun frege (p, q, r) = both (Kernel.frege (p, q, r)) (Kernel.frege (translation p, translation q, translation r))
  fun double_negation p = both (Kernel.double_negation p) (Kernel.double_negation (translation p))
  fun instantiation (t, x, p) = both (Kernel.instantiation (t, x, p)) (Kernel.instantiation (t, x, translation p))
  fun quantified_implication (x, p, q) =
    both (Kernel.quantified_implication (x, p, q)) (Kernel.quantified_implication (x, translation p, translation q))
  fun comprehension (a, x, p) = both (Kernel.comprehension (a, x, p)) (Kernel.comprehension (a, x, translation p))
  val extensionality = both Kernel.extensionality Kernel.extensionality
  val pairing = both Kernel.pairing Kernel.pairing
  val empty_set = both Kernel.empty_set Kernel.empty_set
  fun modus_ponens (a : theorem) (f : theorem) =
    case statement f of
      Implies (p, q) =>
        if p = statement a then theorem q (Kernel.modus_ponens (result a) (result f)) else raise Fail "modus_ponens: another premise"
    | _ => raise Fail "modus_ponens: not an implication"
  fun generalisation x (a : theorem) = theorem (Forall (x, statement a)) (Kernel.generalisation x (result a))

  (* ---- definitions ---- *)
  local
    structure S = ToStage01 (ToStage00)
    structure R = Derived (S)
    val counter = ref 0
    fun new_variable () = (counter := !counter + 1; "#" ^ Int.toString (!counter))
    (* a theorem without assumptions, as one step: later discharges do not make it longer *)
    fun short th = S.stage00 (ToStage00.result th)
    fun follow ab bc =                                     (* from (a -> b) and (b -> c): (a -> c) *)
      case S.statement ab of
        Implies (a, _) => short (S.discharge a (S.modus_ponens (S.modus_ponens (S.assume a) ab) bc))
      | _ => raise Fail "follow: not an implication"
    fun join (a, b) (c, d) = (follow a c, follow d b)      (* pairs of theorems: (p -> q), (q -> p) *)
    fun replace (there, back) (c, c') = (short (S.replace there back (c, c')), short (S.replace back there (c', c)))
  in
    (* p with new variables for all quantified ones, and the proofs of both directions *)
    fun renamed p =
      (case p of
           Implies (q, r) =>
             let val ((q', hq), (r', hr)) = (renamed q, renamed r)
             in (Implies (q', r'), join (replace hq (p, Implies (q', r))) (replace hr (Implies (q', r), Implies (q', r')))) end
         | Forall (x, q) =>
             let
               val (q', hq) = renamed q
               val y = new_variable ()
               val (there, back) = R.renaming y (x, q')
             in (Forall (y, substitute (y, x, q')), join (replace hq (p, Forall (x, q'))) (short there, short back)) end
         | _ => let val th = short (S.discharge p (S.assume p)) in (p, (th, th)) end)
    fun define (d, xs, p) =
      let
        fun distinct [] = true | distinct (x :: xs) = not (List.exists (fn y => y = x) xs) andalso distinct xs
        fun closed xs p =
          let fun known x = List.exists (fn y => y = x) xs in
            case p of
              False => true | In (a, b) => known a andalso known b | Implies (q, r) => closed xs q andalso closed xs r
            | Forall (y, q) => closed (y :: xs) q | Defined (_, ys) => List.all known ys
          end
        val _ = if Option.isSome (definition d) then raise Fail ("define: " ^ d ^ " is defined already")
                else if not (distinct xs) then raise Fail "define: a repeated parameter"
                else if not (closed xs p) then raise Fail "define: another free variable" else ()
        val old = translation p
        val (template, (there, back)) = renamed old
        val equivalent = ToStage00.result (List.foldr (fn (x, th) => S.generalisation x th) (R.iff_intro back there) xs)
        val _ = table := {name = d, parameters = xs, formula = p, template = template} :: !table
      in theorem (List.foldr Forall (Iff (Defined (d, xs), p)) xs) equivalent end
  end
end;
