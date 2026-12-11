(*<*)
theory Local_Targets
  imports "Isabelle_DOF.scholarly_paper"
  keywords "Definition_in*" "Theorem_in*" :: document_body
begin
(*>*)

text\<open>
  The Isabelle/DOF release in the AFP for Isabelle 2026 provides the commands \<^verbatim>\<open>Definition*\<close> and
  \<^verbatim>\<open>Theorem*\<close> only on the theory level. This theory adds the variants \<^verbatim>\<open>Definition_in*\<close> and
  \<^verbatim>\<open>Theorem_in*\<close>, which can also be used inside a \<^verbatim>\<open>context\<close> block of a locale, or with a
  target as in \<^verbatim>\<open>Theorem_in* (in L)\<close>. The text is then checked in the context of the locale,
  while the document instance remains global; the typeset result is the same.
  Later releases of Isabelle/DOF provide this for the standard commands.
\<close>

ML\<open>
local
  (* run a theory transformation from within a local theory, keeping the global name space *)
  fun global_background_theory cmd lthy =
    let val naming = Sign.naming_of (Proof_Context.theory_of lthy)
    in Local_Theory.background_theory (Sign.map_naming (K naming) #> cmd) lthy end

  fun targeted_cmd keyword name descr default_class key =
    Outer_Syntax.command keyword descr
      (Parse.opt_target -- (ODL_Meta_Args_Parser.attributes -- Parse.document_source)
        >> (fn (target, (meta_args, text)) =>
             let
               fun cmd thy =
                 let
                   val ddc = Config.get_global thy default_class
                   val default = SOME (if ddc = "" then \<^const_name>\<open>math_content\<close> else ddc)
                 in
                   Onto_Macros.enriched_formal_statement_command default [("mcc", key)]
                     meta_args thy
                 end
               val present =
                 Toplevel.presentation_context
                 #> Monitor_Command_Parser.document_output_reports name
                      {markdown = true, body = true} [\<^const_name>\<open>mcc\<close>]
                      (Onto_Macros.transform_attr [(\<^const_name>\<open>mcc\<close>, key)]) meta_args text
             in
               Toplevel.local_theory_presentation NONE target (global_background_theory cmd) present
             end))
in

val _ = targeted_cmd \<^command_keyword>\<open>Definition_in*\<close> "Definition*" "Freeform Definition"
          Definition_default_class \<^const_name>\<open>defn\<close>

val _ = targeted_cmd \<^command_keyword>\<open>Theorem_in*\<close> "Theorem*" "Freeform Theorem"
          Theorem_default_class \<^const_name>\<open>theom\<close>

end
\<close>

(*<*)
end
(*>*)
