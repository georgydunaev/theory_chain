(* theory_chain/Stage00/workshop/to_stage00.ML: translate a theorem of BASE and report its size. *)
fun to_stage00 name th =
  let
    open Translator
    val timer = Timer.startRealTimer ()
    val steps_before = !steps
    fun size p = case p of L.Implies (a, b) => 1 + size a + size b | L.Forall (_, a) => 1 + size a | _ => 1
    val result = from_base th
    val _ = print ("\n@@Stage00 theorem " ^ name ^ ": " ^ Int.toString (size (Kernel.statement result)) ^ " symbols, "
      ^ Int.toString (!steps - steps_before) ^ " kernel steps, " ^ Int.toString (!class_count) ^ " definitions, "
      ^ Time.toString (Timer.checkRealTimer timer) ^ " s\n")
  in TextIO.flushOut TextIO.stdOut; result end
  handle Translator.TRANSLATE m => (print ("\n@@FAILED " ^ name ^ ": " ^ m ^ "\n");
    List.app (fn p => print ("\n@@ at " ^ String.extract (PolyML.makestring p ^ CharVector.tabulate (900, fn _ => #" "), 0, SOME 900) ^ "\n"))
      (List.take (!Translator.failures, Int.min (1, List.length (!Translator.failures))));
    raise Fail name);
