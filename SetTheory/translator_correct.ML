(* theory_chain/SetTheory/translator_correct.ML: the result of the program in translator.ML is always correct, proved in Stage04.
   Load after writers.ML. Untrusted: each step is made by S. *)
functor TranslatorCorrect (structure Before : STAGE03 structure S : STAGE04 where type stage03 = Before.theorem
                           val definitions : Kernel.theorem list) =
struct
  structure W = Writers (structure Before = Before structure S = S val definitions = definitions)
  open Terms S W.K_.P.M.H.Tools.Rules W.K_.P.M Names W.K_.P.M.H CodeNames QuantifierNames ProgramNames ProofNames CheckerNames CorrectNames W.K_.P W.K_ W
  structure Tr = Translator
  type part = Tr.part
  val (self_name, replace_name) = (Tr.self_name, Tr.replace_name)
  val basic_names = self_name :: List.map (fn p : part => #name p) Tr.basic_parts
  fun same_facts _ _ th = th

  (* ---- the parts without recursion ---- *)
  (* what is assumed about the variables for programs, and what is proved about the programs themselves *)
  val basic_assumed = List.map (fn p : part => assumed_law (part_spec (v (#name p)) p)) (Tr.itself_spec :: Tr.basic_parts)
  fun coded_part ({env, commands, ...} : part) = coded (Tr.writer env commands)
  val basic_laws = List.map (fn p : part => law_of_commands (basic_names, basic_assumed, [], same_facts) (#commands p) (part_spec (coded_part p) p)) Tr.basic_parts

  (* ---- the program itself: input (i, p), for each formula p ---- *)
  val self = v self_name
  val itself_named = Tr.itself_program (fn p : part => Any (v (#name p)))
  val does_itself = does (coded itself_named, self)
  (* p, a pattern: for all i the program writes a proof of the facts about i and p *)
  fun itself_makes (i, p) = List.map (Tr.put [("i", i), ("p", p)]) (#makes Tr.itself_spec)
  val i0 = "j0"                                            (* no rule has a variable with this name *)
  fun works_spec p = {vars = [i0], f = self, env = D (X self_name, D (X i0, p)), needs = [], extra = no_extra, makes = itself_makes (X i0, p)}
  fun works p = law_formula (works_spec p)
  (* for each part: its variables without i, and what is assumed: some variables are different, and that the program works for the parts of p *)
  fun differ (a, b) = Not (Equal (v a, v b))
  val [part_bottom, part_ii, part_ib, part_ai, part_ab, part_to, part_all_i, part_all_k] = Tr.itself_parts
  fun branch_spec f (p : part, extra) =
    let val {vars, env, needs, makes, ...} = part_spec f p in {vars = vars, f = f, env = env, needs = needs, extra = fn (_ : term) => extra, makes = makes} end
  val (wp, wq) = (works (X "p"), works (X "q"))
  val itself_branches = [(part_bottom, []), (part_ii, []), (part_ib, [differ ("b", "i")]), (part_ai, [differ ("a", "i")]),
    (part_ab, [differ ("a", "i"), differ ("b", "i")]), (part_to, [wp, wq]), (part_all_i, [wp]), (part_all_k, [differ ("k", "i"), wp])]
  fun branch_law names laws (p : part, extra) =
    let val differ = List.mapPartial (fn h => case h of Implies (Defined _, False) => SOME (assume h) | _ => NONE) extra
    in law_of_commands (names, laws, differ, same_facts) (#commands p) (branch_spec (coded_part p) (p, extra)) end
  val itself_laws = List.map (branch_law [self_name] (List.map (assumed_law o works_spec o X) ["p", "q"])) itself_branches

  (* a program that chooses between parts, for one input: the result of the part gives the result of the whole. f: the name of the whole.
     known: what is known about the variables: that they are sets, or different, and what the part needs *)
  fun chosen (f, program, does_f, names) (spec as {vars, env, makes, ...}, branch) known =
    let
      val e = value env
      val th = values (assume (law_formula spec)) (List.map v vars @ [sv, yv])
      val hyps = law_hyps spec (sv, yv)
      val th = cut (List.map (fn h => by known h) hyps) th
      val makes = List.map value makes
      val all = (v branch, e, sv, yv, makes)
    in open_result all (is (result_formula all) th) (fn (s1, y1) => fn a :: b :: c :: run :: rest =>
         let
           val input = Pair_tree (env_tree env, Set_tree sv)
           val (_, th) = run_program {known = a :: known @ List.map (assume o Set o v) names @ digits_sets, unfold = fn _ => fn _ => fn _ => (Set_tree s1, run)}
             (List.map (Any o v) names) program input
           val run = cut [th] (values (assume does_f) [Ordered (e, sv), s1])
         in has_result (v f, e, sv, yv, makes) (s1, y1) (a :: b :: c :: run :: rest) end
       | _ => raise Fail "chosen") end
(*#*)
  (* the laws of the parts are assumed for their names. known: the variables of p are sets, and the program works for its parts *)
  val basic_hyps = [Set sv, Set yv, correct (sv, yv)]
  fun itself_result p = result_formula (self, value (D (X self_name, D (X "i", p))), sv, yv, List.map value (itself_makes (X "i", p)))
  val itself_names = self_name :: List.map (fn p : part => #name p) Tr.itself_parts
  fun itself_chosen (p, extra) known =
    chosen (self_name, itself_named, does_itself, itself_names) (branch_spec (v (#name p)) (p, extra), #name p) (known @ List.map assume (Set (v "i") :: basic_hyps))
  fun works_from p th = is (works p) (close ["i", "tr.s", "tr.y"] (given (Set (v "i") :: basic_hyps) (is (itself_result p) th)))
  (* the cases for p: the conditions, equations or that two variables are different *)
  fun by_part known p (branch, conditions) =
    let
      val here = List.map assume conditions
      val equal = List.mapPartial (fn h => case statement h of Defined _ => SOME (Q.symmetric h) | _ => NONE) here
    in given conditions (Q.replace equal (itself_chosen branch (here @ known)) (itself_result p)) end
  val [b_bottom, b_ii, b_ib, b_ai, b_ab, b_to, b_all_i, b_all_k] = itself_branches
  fun member p q = C (3, D (p, q))
  fun same (a, b) = Equal (v a, v b)
  fun sets_known xs = List.map (assume o Set o v) xs
  val works_bottom = works_from Tr.bottom (itself_chosen b_bottom [])
  val works_member =                                       (* a, b *)
    let
      val p = member (X "a") (X "b")
      val (yes, no) = (fn x => same (x, "i"), fn x => differ (x, "i"))
      val cases = List.map (by_part (sets_known ["a", "b"]) p)
        [(b_ii, [yes "a", yes "b"]), (b_ib, [yes "a", no "b"]), (b_ai, [no "a", yes "b"]), (b_ab, [no "a", no "b"])]
    in close ["a", "b"] (given [Set (v "a"), Set (v "b")] (works_from p (by cases (itself_result p)))) end
  val works_to =                                           (* p, q *)
    let val hyps = [Set (v "p"), Set (v "q"), wp, wq]
        val p = Tr.to (X "p", X "q")
    in close ["p", "q"] (given hyps (works_from p (itself_chosen b_to (List.map assume hyps)))) end
  val works_all =                                          (* k, p *)
    let val hyps = [Set (v "k"), Set (v "p"), wp]
        val p = Tr.all (X "k", X "p")
        val cases = List.map (by_part (List.map assume hyps) p) [(b_all_i, [same ("k", "i")]), (b_all_k, [differ ("k", "i")])]
    in close ["k", "p"] (given hyps (works_from p (by cases (itself_result p)))) end
end;
