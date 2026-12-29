(* Currently Checks for sync patterns *)

val syntax_tree_precheck :
  Config.compile_config -> Lang.compilation_unit -> unit

(** Rejects endpoints and registers that share a name within a process. The header endpoints carry
    the file they come from, or [None] for the file of the process. *)
val check_duplicate_names :
  string -> (string option * Lang.endpoint_def Lang.ast_node) list -> Lang.proc_def_body -> unit
