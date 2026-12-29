open CompileHelpers
  
let debug_types out config =
    DebugDriver.debug_types_custom out config

      

(* A process name defined twice (in one file or across imports) would silently resolve to one of them. *)
let check_duplicate_procs ?recover cunits =
  let same_file a b =
    a = b || (try Unix.realpath a = Unix.realpath b with Unix.Unix_error _ -> false) in
  let seen = Hashtbl.create 32 in
  List.iter (fun (file_name, (cunit : Lang.compilation_unit)) ->
    List.iter (fun (proc : Lang.proc_def) ->
      match Hashtbl.find_opt seen proc.name with
      | None -> Hashtbl.add seen proc.name (file_name, proc.span)
      | Some (first_file, first_span) when same_file first_file file_name && first_span = proc.span -> ()
      | Some (first_file, first_span) ->
          let msg = Except.[
            Text (Printf.sprintf "Process '%s' is defined more than once:" proc.name);
            codespan_in first_file first_span;
            codespan_in file_name proc.span;
          ] in
          match recover with
          | Some report -> report msg
          | None -> raise_compile_error None msg
    ) cunit.procs
  ) (List.rev cunits)

(* Runs once every file is parsed, since an interface may come from an import. *)
let check_duplicate_names ?recover cunits =
  let interfaces = List.concat_map (fun (file, (cunit : Lang.compilation_unit)) ->
    List.map (fun (sd : Lang.session_def Lang.ast_node) -> (sd.d.name, (file, sd))) cunit.session_defs) cunits in
  List.iter (fun (file_name, (cunit : Lang.compilation_unit)) ->
    List.iter (fun (proc : Lang.proc_def) ->
      match proc.body with
      | Extern _ -> ()
      | Native body ->
        (* Interfaces of one process may share an endpoint. *)
        let header = List.fold_left (fun header (itf : Lang.identifier Lang.ast_node) ->
          match List.assoc_opt itf.d interfaces with
          | None -> header
          | Some (file, sd) ->
            let is_new (ep : Lang.endpoint_def Lang.ast_node) =
              not (List.exists (fun (_, (e : Lang.endpoint_def Lang.ast_node)) -> e.d.name = ep.d.name) header) in
            header @ (List.filter is_new sd.d.params |> List.map (fun ep -> (Some file, ep)))
        ) (List.map (fun ep -> (None, ep)) proc.args) proc.interface in
        try WellFormedCheck.check_duplicate_names proc.name header body
        with Except.TypeError msg ->
          match recover with
          | Some report -> report (with_file_name file_name msg)
          | None -> raise_compile_error (Some file_name) msg
    ) cunit.procs
  ) (List.rev cunits)

let parse ?recover config =
  let open Config in
  let toplevel_filename = List.hd config.input_filenames in
  let cunits = ref [] in
  (
    try parse_recursive ?recover cunits (ref Utils.StringSet.empty) config toplevel_filename
    with
      | Except.TypeError msg -> raise_compile_error None msg
  );
  check_duplicate_procs ?recover !cunits;
  check_duplicate_names ?recover !cunits;
  (try SessionHelper.resolve_member_spawns (List.map snd !cunits)
   with Except.TypeError msg ->
     (match recover with Some report -> report msg | None -> raise_compile_error None msg));
  List.iter (fun (file_name, cunit) ->
    DebugLog.file "ast" (Filename.basename file_name ^ ".dot") (AstDump.print cunit)
  ) !cunits;
  !cunits

let compile_units out config cunits =
  let open Config in
  (* collect all channel class and type definitions *)
  let all_channel_classes = List.concat_map (fun (_, cunit) -> let open Lang in cunit.channel_classes) cunits in
  let all_session_defs = List.concat_map (fun (_, cunit) -> let open Lang in cunit.session_defs) cunits in

  let all_pool_defs = List.concat_map (fun (_, cunit) -> let open Lang in cunit.pools) cunits in
  let all_type_defs = List.concat_map (fun (_, cunit) -> let open Lang in cunit.type_defs) cunits in
  let all_procs = List.concat_map (fun (file_name, cunit) -> let open Lang in List.map (fun p -> (file_name, p)) cunit.procs) cunits in
  let all_func_defs = List.concat_map (fun (_, cunit) -> let open Lang in cunit.func_defs) cunits in
  let all_macro_defs = List.concat_map (fun (_, cunit) -> let open Lang in cunit.macro_defs) cunits in
  let proc_map = List.map (fun (file_name, proc) -> (let open Lang in (proc:proc_def).name, (proc, file_name))) all_procs
    |> Utils.StringMap.of_list in
  let sched = BuildScheduler.create () in
  (* add processes that are concrete *)
  List.iter (fun (file_name, proc) ->
    let open Lang in
    if proc.params = [] then
      let _ = BuildScheduler.add_proc_task sched file_name Lang.code_span_dummy proc.name [] in ()
  ) all_procs;
  let modules_visited = ref Utils.StringSet.empty in
  let event_graph_complete = ref false in
  let graph_collection_queue = Queue.create () in
  while not !event_graph_complete do
    match BuildScheduler.next sched with
    | None -> event_graph_complete := true
    | Some task -> (
      if Utils.StringSet.mem task.module_name !modules_visited |> not then (
        modules_visited := Utils.StringSet.add task.module_name !modules_visited;
        let proc_file_opt = Utils.StringMap.find_opt
          (let open BuildScheduler in task.proc_name)
          proc_map in
        let open Except in
        match proc_file_opt with
        | None ->
          let procs = Utils.StringMap.bindings proc_map |> List.map (fun (name, _) -> (name, "process")) in
          raise_compile_error None (
            Text (Printf.sprintf "no process named `%s`" task.proc_name)
            :: codespan_in task.file_name task.codespan
            :: did_you_mean task.proc_name procs)
        | Some (proc, file_name) ->
          let cunit = let open Lang in
            (* hacky *)
            {cunit_file_name = Some file_name;
            channel_classes = all_channel_classes; type_defs = all_type_defs;
            session_defs = all_session_defs; pools = all_pool_defs; procs = [proc]; imports = []; _extern_procs = [];
            session_refs = [];
            func_defs = all_func_defs;
            macro_defs = all_macro_defs} in
          let graph_collection =
            let build () =
              GraphBuildDriver.build ~all_procs:(List.map snd all_procs) config sched task.module_name task.param_values cunit
            in
            match
              if task.codespan = Lang.code_span_dummy then build ()
              else Except.with_span task.codespan build
            with
            | res -> res
            | exception exc ->
              (
                let msg =
                  match exc with
                  | EventGraph.LifetimeCheckError msg
                  | Except.TypeError msg
                  | Except.UnimplementedError msg
                  | EventGraph.EventGraphError msg -> msg
                  | Except.InternalError msg -> internal_error_message msg
                  | _ -> raise exc
                in
                raise_compile_error (Some file_name) msg
              )
          in
          Queue.add graph_collection graph_collection_queue
      )
    )
  done;
  if config.just_check then
    ()
  else begin
    (* generate preamble *)
    Codegen.generate_preamble out;
    (* pull code from imported external files *)
    let visited_extern_files = ref Utils.StringSet.empty in
    let open Lang in
    List.iter (fun (file_name, cunit) ->
      List.iter (fun {is_extern; file_name = imp_file_name; _} ->
        if is_extern then
          let imp_file_name_canonical = canonicalise_file_name file_name imp_file_name in
          if Utils.StringSet.mem imp_file_name_canonical !visited_extern_files |> not then (
            visited_extern_files := Utils.StringSet.add imp_file_name_canonical !visited_extern_files;
            try Codegen.generate_extern_import out imp_file_name_canonical
            with Sys_error msg -> raise_compile_error (Some file_name) [Except.Text msg]
          )
      ) cunit.imports
    ) cunits;
    (* generate the code from event graphs *)
    let all_collections = Queue.to_seq graph_collection_queue |> List.of_seq in
    let all_event_graphs = List.concat_map (fun collection -> let open EventGraph in collection.event_graphs) all_collections in
    List.iter (fun graphs ->
      try Codegen.generate out config
       {graphs with EventGraph.external_event_graphs = all_event_graphs}with
      | Except.CodegenError msg
      | Except.TypeError msg -> raise_compile_error None msg
      | Except.InternalError msg -> raise_compile_error None (internal_error_message msg)
          ) all_collections 
  end

let compile out config =
  let open Config in
  CliOutput.verbose := config.verbose || config.verbose_max;
  Option.iter (fun dir -> DebugLog.enable dir; at_exit DebugLog.report) config.log_dir;
  if config.debug_mode then(
    CliOutput.status "Debug mode enabled";
    debug_types out config
  )
  else
    parse config |> compile_units out config