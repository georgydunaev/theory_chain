(* theory_chain/Stage01/workshop/translate_theorems.ML: the theorems of a theorem.ML as theorems of Stage01, with
   the number of kernel steps next to the number for Stage00. Load after Stage00/workshop/translate_theorems.ML
   and ../kernel.ML. *)
structure TranslatorTo01 = TranslatorTo (
  open Stage01
  val with_assumptions = SOME (assume, discharge)
  val prefix = "stage01_");
val stage01_theorems = List.map (fn (name, th) =>
  let
    val before = !TranslatorTo01.steps
    val timer = Timer.startRealTimer ()
    val result = TranslatorTo01.from_base th
    val _ = if List.null (Stage01.assumptions result) then () else raise Fail "an assumption is left"
  in
    print ("\n@@Stage01 theorem " ^ name ^ ": " ^ Int.toString (!TranslatorTo01.steps - before) ^ " kernel steps, " ^
      Time.toString (Timer.checkRealTimer timer) ^ " s\n");
    TextIO.flushOut TextIO.stdOut; (name, result)
  end) Theorem.all_theorems;
val _ = print ("\n@@all theorems: " ^ Int.toString (!Translator.steps) ^ " kernel steps in Stage00, " ^
  Int.toString (!TranslatorTo01.steps) ^ " in Stage01\n");
