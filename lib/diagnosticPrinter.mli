(** Renders error and warning messages for the terminal. *)

type severity = Error | Warning

(** Renders a message: a headline from its first [Text], then code snippets,
    notes and help lines. [color] colours the severity. *)
val render : ?color:bool -> severity -> Except.error_message -> string

(** Prints a rendered message followed by a blank line. *)
val print : out_channel -> severity -> Except.error_message -> unit
