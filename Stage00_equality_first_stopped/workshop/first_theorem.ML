(* theory_chain/Stage00/workshop/first_theorem.ML: the first theorem of the chain as theorems of the
   kernel of BASE. Load after definitions.ML. *)
structure FirstTheorem =
struct
  local
    open BaseLanguage Translation Definitions
    structure D = BaseTrees
    fun size p = let val n = ref 0 val _ = all_terms (fn _ => fn _ => (n := !n + 1; true)) 0 p in !n end
    fun report name th =
      let val p = BasePedestal.concl th
      in if meta_free p andalso only_names [] p
         then print ("\n@@BASE kernel theorem " ^ name ^ ", closed, " ^ Int.toString (size p) ^ " subterms\n")
         else raise BASE (name ^ " is not closed") end
    fun closed_theorem hs th = D.theorem (BaseInference.generalise (Inductive.free_names (List.foldr Imp (D.concl th) hs) @ Inductive.globals) hs th)
  in
    (* for each relation: a class with its definition exists *)
    val existence = List.map (fn r =>
      let val timer = Timer.startRealTimer ()
          val th = closed_theorem [z_in_w2] (exists_theorem r)
          val _ = report ("exists_" ^ #meta r) th
          val _ = print (Time.toString (Timer.checkRealTimer timer) ^ " s\n")
      in (#meta r, th) end) relations

    val conditions = [w_in_w2, z_in_w2, z_new, axioms_translated]
    val definitions = List.concat (List.map (fn r => [closed (v (class_name r)) r, least (v (class_name r)) r]) relations)
    fun first_theorem name th =
      let val th = closed_theorem (definitions @ List.map define conditions) (conclude conditions th)
          val _ = report name th in th end
    val translation_exists = first_theorem "translation_exists" Translation.translation_exists
    val translation_unique = first_theorem "translation_unique" Translation.translation_unique
    val theorem = first_theorem "translated_theorem" MainTheorem.translated_theorem
    val _ = print ("lemmas: " ^ Int.toString (List.length (!Inductive.lemmas)) ^ "\n")
  end
end;
