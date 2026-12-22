(* theory_chain/Stage00/workshop/first_theorem.ML: the first theorem of the chain as theorems of the
   kernel of BASE. Load after definitions.ML. *)
structure FirstTheorem =
struct
  local
    open BaseLanguage Translation Definitions
    structure D = BaseTrees
    fun report name th =
      let val p = BaseKernel.concl th
      in if meta_free p andalso only_names [] p then print ("\n@@BASE kernel theorem " ^ name ^ ", closed\n")
         else raise BASE (name ^ " is not closed") end
    fun closed_theorem name hs th =
      let val th = D.theorem (BaseInference.generalise (Inductive.free_names (List.foldr Imp (D.concl th) hs) @ Inductive.globals) hs th)
      in (report name th; th) end
    val definitions = List.concat (List.map (fn r => [closed (v (class_name r)) r, least (v (class_name r)) r]) relations)
    fun about_the_classes name th = closed_theorem name definitions (conclude [] th)
  in
    (* for each relation: a class with its definition exists. Otherwise the theorems could be about nothing *)
    val existence = List.map (fn r => ("exists_" ^ #meta r, closed_theorem ("exists_" ^ #meta r) [] (exists_theorem r))) relations
    val translation_exists = about_the_classes "translation_exists" Translation.translation_exists
    val translation_unique = about_the_classes "translation_unique" Translation.translation_unique
    val translated_theorem = about_the_classes "translated_theorem" Translation.translated_theorem
    val nothing_new = about_the_classes "nothing_new" Translation.nothing_new
    val all_theorems = existence @ [("translation_exists", translation_exists), ("translation_unique", translation_unique),
                                    ("translated_theorem", translated_theorem), ("nothing_new", nothing_new)]
  end
end;
