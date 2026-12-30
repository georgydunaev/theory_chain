(* theory_chain/SetTheory/deduction_correct.ML: the result of the program in deduction_translator.ML is always correct, proved in Stage04.
   Load after step_translation.ML and deduction_translator.ML. Untrusted: each step is made by S. *)
functor DeductionCorrect (structure Before : STAGE03 structure S : STAGE04 where type stage03 = Before.theorem
                          val definitions : Kernel.theorem list) =
struct
  structure D = DeductionTranslator
  (* of StepTranslation only the parts are used that are not about dropped facts: here no list of a sequent is left *)
  structure Common = StepTranslation (structure Before = Before structure S = S val definitions = definitions
    val source_rules = StageRules.stage01_rules val target_rules = Stage00Rules.stage00_rules
    val dropped = StageRules.list val main_rule = 38
    val programs = D.names val basic_parts = D.basic_parts
    val step_named = D.step_named
    val translator = D.translator)
  open Terms S Common.W.K_.P.M.H.Tools.Rules Common.W.K_.P.M Names Common.W.K_.P.M.H CodeNames QuantifierNames ProgramNames ProofNames CheckerNames CorrectNames Common.W.K_.P Common.W.K_ Common.W Common
end;
