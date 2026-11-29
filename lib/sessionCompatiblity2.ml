open Lang
open Except
open SessionAutomaton2
open SessionBuildAutomaton2

(* A composed subsystem exposes only its remaining boundary to the next member. *)
type product_input = {
  member_id : identifier;
  automaton : typeAutomaton;
  messages : MsgSet.t;
  progress_ids : identifier list; (* Original members, including those hidden by composition. *)
}

let lookup_channel_class channel_classes class_id span =
  match
    List.find_opt
      (fun (channel_class : channel_class_def) -> channel_class.name = class_id)
      channel_classes
  with
  | Some channel_class -> channel_class
  | None ->
      raise
        (TypeError
           [
             Text ("Undefined channel class " ^ class_id);
             codespan_local span;
           ])

let find_pool_channel pool_id member_id endpoint pool_channels span =
  match
    List.find_opt
      (fun (channel : channel_def ast_node) ->
        channel.d.endpoint_left = endpoint || channel.d.endpoint_right = endpoint)
      pool_channels
  with
  | Some channel -> channel
  | None ->
      raise
        (TypeError
           [
             Text
               (Printf.sprintf
                  "Endpoint %s used by interface member %s is not defined in pool %s"
                  endpoint member_id pool_id);
             codespan_local span;
           ])

let normalized_endpoint channel endpoint =
  if endpoint = channel.d.endpoint_right then channel.d.endpoint_left else endpoint

let channel_message_set channel_classes channel endpoint =
  let channel_class =
    lookup_channel_class channel_classes channel.d.channel_class channel.span
  in
  let normalized_ep = normalized_endpoint channel endpoint in
  List.fold_left
    (fun acc (message : message_def) ->
      MsgSet.add { endpoint = normalized_ep; msg = message.name } acc)
    MsgSet.empty channel_class.messages

let interface_argument_message_set channel_classes
    (pool_def : interface_pool_def ast_node) (member : interface_mem_def ast_node)
    (intf_inst : interface_instantiation) =
  List.fold_left
    (fun acc endpoint ->
      let channel =
        find_pool_channel pool_def.d.pool_id member.d.inf_mem_id endpoint
          pool_def.d.pool_channels member.span
      in
      MsgSet.union acc (channel_message_set channel_classes channel endpoint))
    MsgSet.empty intf_inst.params


(* An inline type on a pool endpoint takes all messages of its channel class, when defined. *)
let inline_message_set channel_classes (pool : interface_pool_def ast_node)
    (member : interface_mem_def ast_node) messages =
  MsgSet.fold (fun (msg : message_specifier) acc ->
    match List.find_opt (fun (c : channel_def ast_node) -> c.d.endpoint_left = msg.endpoint)
            pool.d.pool_channels with
    | Some channel when List.exists (fun (c : channel_class_def) -> c.name = channel.d.channel_class)
                          channel_classes ->
        let declared = channel_message_set channel_classes channel msg.endpoint in
        if not (MsgSet.mem msg declared) then
          raise (TypeError ([
            Text (Printf.sprintf "channel class `%s` has no message `%s`, used by pool member `%s`"
              channel.d.channel_class msg.msg member.d.inf_mem_id);
            codespan_local member.span]
            @ did_you_mean msg.msg (List.map (fun (m : message_specifier) -> (m.msg, "message"))
                (MsgSet.elements declared))));
        MsgSet.union acc declared
    | _ -> acc) messages messages

let prepare_pool ?override ?proc_member channel_classes session_defs pool =
  let session_ids = SessionHelper.preprocess_pool_for_compatibility ?override ?proc_member pool session_defs in
  let message_sets = List.map (fun (member : interface_mem_def ast_node) ->
    let messages = match member.d.interface_def, member.d.interface_class_id, member.d.member_proc with
      | None, Some instance, _ | None, None, Some instance ->
          interface_argument_message_set channel_classes pool member instance
      | _ ->
          let session_node, _ = List.find
            (fun (_, id) -> id = member.d.inf_mem_id) session_ids in
          inline_message_set channel_classes pool member (messages_of_session_type session_node.d)
    in
    (member.d.inf_mem_id, messages)) pool.d.interface_members
  in
  (session_ids, message_sets)

let endpoint_users members endpoint =
  List.filter_map (fun input ->
    if MsgSet.exists (fun (m : message_specifier) -> m.endpoint = endpoint) input.messages
    then Some input.member_id else None) members

(* Messages on an undeclared endpoint that only one member uses. *)
let inferred_boundary (pool : interface_pool_def ast_node) members =
  let declared = List.concat_map (fun (c : channel_def ast_node) ->
    [c.d.endpoint_left; c.d.endpoint_right]) pool.d.pool_channels in
  List.concat_map (fun input ->
    List.map (fun msg -> (msg, input.member_id)) (MsgSet.elements input.messages)) members
  |> List.filter (fun ((msg : message_specifier), _) ->
       not (List.mem msg.endpoint declared)
       && List.length (endpoint_users members msg.endpoint) = 1)

(* Inferred boundary grouped by endpoint. *)
let boundary_by_endpoint members boundary =
  List.sort_uniq compare (List.map (fun ((m : message_specifier), _) -> m.endpoint) boundary)
  |> List.map (fun endpoint ->
       (endpoint, endpoint_users members endpoint,
        List.filter (fun ((m : message_specifier), _) -> m.endpoint = endpoint) boundary))

let code s = "`" ^ s ^ "`"

let describe_endpoint (endpoint, users, msgs) =
  Printf.sprintf "endpoint %s is used only by %s: %s" (code endpoint)
    (String.concat ", " (List.map code users))
    (String.concat ", " (List.map (fun (m, _) -> code (string_of_msg_spec m)) msgs))

let boundary_summary members boundary =
  if boundary = [] then []
  else
    (boundary_by_endpoint members boundary
     |> List.map (fun (endpoint, users, msgs) ->
          Printf.sprintf "Inferred boundary on endpoint %s (used only by %s): {%s}"
            endpoint (String.concat "," users)
            (String.concat "," (List.map (fun (m, _) -> string_of_msg_spec m) msgs))))
    @ [ "The check assumes the environment takes inferred boundary messages." ]

let warn_inferred_boundary (pool : interface_pool_def ast_node) members = function
  | [] -> ()
  | ((first, first_member) :: _) as boundary ->
      let span = match List.find_opt (fun (m : interface_mem_def ast_node) ->
          m.d.inf_mem_id = first_member) pool.d.interface_members with
        | Some m -> m.span
        | None -> pool.span in
      let example = match pool.d.pool_channels with
        | c :: _ -> Printf.sprintf " (e.g. `%s.%s`)" c.d.endpoint_left first.msg
        | [] -> "" in
      Except.warn (
        [ Text (Printf.sprintf "pool `%s` has inferred boundary messages: no member takes their other side"
            pool.d.pool_id);
          codespan_local span ]
        @ List.map (fun e -> Note (describe_endpoint e)) (boundary_by_endpoint members boundary)
        @ [ Note "the check assumes the environment takes a boundary message whenever it is asked";
            Help (Printf.sprintf "to make a message internal, use an endpoint declared in the pool%s; its channel class then fixes the pool's messages" example) ])

let write_automaton_dot category name automaton =
  DebugLog.file category name (fun out ->
    print_automaton_dot ~show_guards:true ~show_transition_debug:true
      ~show_empty_boundary:true automaton out)

let build_members message_sets session_ids verbose =
  List.map (fun (session_node, member_id) ->
    let repeated_type = repeat_with_progress member_id session_node.d in
    let automaton = build_automaton (Some member_id) repeated_type session_node.span in
    let messages = match List.assoc_opt member_id message_sets with
      | Some messages -> messages
      | None -> messages_of_session_type session_node.d
    in
    if verbose then print_automaton_counts automaton stderr;
    write_automaton_dot "type_automata" (member_id ^ ".dot") automaton;
    { member_id; automaton; messages; progress_ids = [member_id] }) session_ids

(* [closed] messages are internal even when only one input mentions them. *)
let compose ?(closed = MsgSet.empty) verbose name inputs =
  let all_messages, shared_messages = List.fold_left
    (fun (seen, shared) input ->
      (MsgSet.union seen input.messages,
       MsgSet.union shared (MsgSet.inter seen input.messages)))
    (MsgSet.empty, MsgSet.empty) inputs in
  let internal_messages = MsgSet.union shared_messages (MsgSet.inter closed all_messages) in
  let boundary_messages = MsgSet.diff all_messages internal_messages in
  let automata = List.map (fun input -> input.member_id, input.automaton) inputs in
  let product = unified_product verbose automata boundary_messages internal_messages in
  TypeAutomaton.change_name name product;
  (product, internal_messages, boundary_messages)

let create_product ?(message_sets = []) session_ids verbose pool_id =
  let members = build_members message_sets session_ids verbose in
  if members = [] then raise (TypeError [Text ("pool `" ^ pool_id ^ "` has no members")]);
  let product, _, _ = compose verbose pool_id members in
  product

(* Stage the full product with internal messages hidden; retain progress and fair markers. *)
let residual_input name product boundary_messages progress_ids =
  let visible_action = function
    | Clock -> Clock
    | Observations observations ->
        Observations (ObservationSet.filter (function
          | Message msg -> MsgSet.mem msg boundary_messages
          | Progress _ | FairBranch _ -> true) observations)
  in
  let automaton = {
    product with
    name;
    total_message_set = boundary_messages;
    transitions = List.map (fun t ->
      { t with action = visible_action t.action }) product.transitions;
  } in
  { member_id = name; automaton; messages = boundary_messages; progress_ids }

let explain_result ~silent name (game : SessionGame2.game_result) =
  let message = if game.compatible then game.summary
    else "Compatibility failed at " ^ name ^ ". " ^ game.summary in
  let message = SessionGame2.explain_trace ~silent name message game.counterexample_trace in
  (game.compatible, message)

(* A residual is itself an input, retaining every original progress obligation. *)
(* [open_messages] may be taken outside [inputs]; all other messages are internal. *)
let check_compatibility_multiparty ?(silent = false) ?(open_messages = MsgSet.empty) inputs pool_id verbose =
  if inputs = [] then
    raise (TypeError [Text ("pool `" ^ pool_id ^ "` has no members")]);
  let progress_ids = List.concat_map (fun input -> input.progress_ids) inputs in
  let t0 = Unix.gettimeofday () in
  let all_messages = List.fold_left (fun acc input -> MsgSet.union acc input.messages) MsgSet.empty inputs in
  let closed = MsgSet.diff all_messages open_messages in
  let product, internal_messages, boundary_messages = compose ~closed (verbose && not silent) pool_id inputs in
  if verbose && silent then print_automaton_counts product stderr;
  let t1 = Unix.gettimeofday () in
  let arena = SessionGame2.build_arena pool_id product in
  let game = SessionGame2.play_arena arena ~progress_ids in
  if verbose then
    CliOutput.status "Time for %s: product %.1fs, game %.1fs" pool_id (t1 -. t0) (Unix.gettimeofday () -. t1);
  write_automaton_dot "product" (pool_id ^ "_product.dot") product;
  DebugLog.file "product" (pool_id ^ "_arena.dot") (SessionGame2.print_arena_dot arena);
  if verbose then
    CliOutput.status "Stage %s (I={%s}; B={%s}): %s"
      pool_id (string_of_msgset internal_messages)
      (string_of_msgset boundary_messages) game.summary;
  let residual = residual_input pool_id product boundary_messages progress_ids in
  if game.compatible then
    write_automaton_dot "product" (pool_id ^ "_residual.dot") residual.automaton;
  let compatible, message = explain_result ~silent pool_id game in
  (compatible, message, residual)
