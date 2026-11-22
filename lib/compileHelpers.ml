exception CompileError of Except.error_message

(** Attributes the code spans of an error message that lack a file to [file_name]. *)
let with_file_name file_name msg =
  let open Except in
  List.map (fun frag ->
    match frag with
    | Codespan (None, codespan) -> Codespan (Some file_name, codespan)
    | Label (None, codespan, label) -> Label (Some file_name, codespan, label)
    | _ -> frag
  ) msg

let issue_tracker_url = "https://github.com/AnvilHDL/pact/issues"

(* Marks a message as describing a bug in the compiler. *)
let internal_error_message (msg : Except.error_message) =
  let open Except in
  let note = Note ("this is a bug in the Pact compiler; please report it at " ^ issue_tracker_url) in
  match msg with
  | Text t :: rest -> (Text ("internal compiler error: " ^ t) :: rest) @ [note]
  | _ -> (Text "internal compiler error" :: msg) @ [note]

(* Describes an exception that escaped the compiler's own error handling. *)
let internal_error_of_exn (e : exn) =
  let text = match e with
    | Failure s -> s
    | Invalid_argument s -> "invalid argument: " ^ s
    | e -> Printexc.to_string e
  in
  internal_error_message [Except.Text text]

let raise_compile_error file_name msg =
  let msg = match file_name with
  | Some file_name -> with_file_name file_name msg
  | None -> msg
  in
  raise (CompileError msg)

let canonicalise_file_name file_origin file_name =
  if Filename.is_relative file_name then
    Filename.concat (Filename.dirname file_origin) file_name
  else
    file_name

(** Parses [filename] and its imports; [recover] receives well-formedness and import errors instead of raising. *)
let rec parse_recursive ?recover cunits parsed_files (config : Config.compile_config) filename =
  if Utils.StringSet.mem filename !parsed_files |> not then (
    parsed_files := Utils.StringSet.add filename !parsed_files;
    let cunit =
      let source_filename = match config.input_filenames with
        | top_level::_ when (config.stdin && top_level = filename) -> "-"
        | _ -> filename
      in
      try
        InChannelCacheableAliasable.with_open_aliased
          source_filename
          filename
          (fun in_data ->
            let lexbuf = Lexing.from_string (Bytes.to_string (in_data.buffer)) in
            lexbuf.Lexing.lex_curr_p <- {lexbuf.Lexing.lex_curr_p with Lexing.pos_fname = filename};
            ignore (ParserHelper.take_session_refs ());
            try Parser.cunit Lexer.read lexbuf
            with
              | Lexer.SyntaxError msg ->
                let open Except in
                [
                  (Text ("Syntax error: " ^ msg));
                  (Codespan (Some filename, {st = Lexing.lexeme_start_p lexbuf; ed = Lexing.lexeme_end_p lexbuf}))
                ] |> raise_compile_error (Some filename)
              (* Errors raised by grammar actions keep their own message. *)
              | Except.TypeError msg -> raise_compile_error (Some filename) msg
              | _ ->
                let open Except in
                [
                  (Text "Syntax error");
                  (Codespan (Some filename, {st = Lexing.lexeme_start_p lexbuf; ed = Lexing.lexeme_end_p lexbuf}))
                ] |> raise_compile_error (Some filename)
          )
      with
        | Sys_error msg ->
          raise_compile_error (Some filename) [Except.Text msg]
    in
    let cunit = {cunit with cunit_file_name = Some filename} in
    (
      try
        WellFormedCheck.syntax_tree_precheck config cunit
      with
        | Except.TypeError msg ->
          match recover with
          | Some report -> report (with_file_name filename msg)
          | None -> raise_compile_error (Some filename) msg
    );
    cunits := (filename, cunit)::!cunits;
    List.iter (fun imp ->
      let open Lang in
      if not imp.is_extern then
        let imported = canonicalise_file_name filename imp.file_name in
        match recover with
        | None -> parse_recursive cunits parsed_files config imported
        | Some report ->
          try parse_recursive ~recover:report cunits parsed_files config imported
          with CompileError msg ->
            (* report a file that cannot be imported at its import directive *)
            report (Except.Text (Printf.sprintf "Cannot import \"%s\":" imp.file_name)
                    :: Except.Codespan (Some filename, imp.span) :: msg)
    ) cunit.imports
  )

