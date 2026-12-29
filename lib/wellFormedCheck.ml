open Lang

(* A blocking arm waits across cycles, so an offer with an else arm takes only instant arms. *)
let check_blocking_else span (sty : session_type) =
  let is_else (o : offering_session_type) = match o.trigger with AtomDelay _ -> true | _ -> false in
  let is_blocking (o : offering_session_type) = match o.trigger with
    | AtomicAct (AtomBMsg _) -> true
    | AtomConjunction acts -> List.exists (function AtomBMsg _ -> true | AtomNBMsg _ -> false) acts
    | _ -> false
  in
  let rec go sty = match sty with
    | StyOffer offs | StyXOffer offs | StyFairXOffer offs | StyOfferMatch (offs, _) ->
        if List.exists is_else offs && List.exists is_blocking offs then
          raise (Except.TypeError [
            Text ("A blocking arm cannot sit beside an else arm; use #m for an arm decided this cycle: "
                  ^ string_of_protocol sty);
            Except.codespan_local span]);
        List.iter (fun (o : offering_session_type) ->
          (match o.trigger with AtomTerminal t -> go t | _ -> ());
          Option.iter go o.continuation) offs;
        (match sty with StyOfferMatch (_, cases) -> List.iter (fun c -> go c.match_body) cases | _ -> ())
    | StySeq (a, b) | StyChoice (a, b) | StyFairChoice (a, b) | StyParallel (a, b) | StyLet (_, a, b) -> go a; go b
    | StyFuture a | StyRec (_, a) | StyForall (_, _, _, a, _) | StyAtom (AtomTerminal a) -> go a
    | StyAtom _ | StySkip | StyEnd _ | StyVar _ -> ()
  in
  go sty

(* Rejects a name declared twice in [scope]; each entry is (name, kind, file, span). *)
let check_distinct scope (declared : (identifier * string * string option * code_span) list) =
  let report name (kind1, file1, span1) (kind2, file2, span2) : unit =
    let open Except in
    if kind1 <> kind2 then
      raise (TypeError [
        Text (Printf.sprintf "`%s` names both an %s and a %s in `%s`" name kind1 kind2 scope);
        Label (file1, span1, Printf.sprintf "`%s` is an %s here" name kind1);
        Label (file2, span2, Printf.sprintf "`%s` is a %s here" name kind2);
        Help (Printf.sprintf "rename the %s or the %s" kind1 kind2)])
    else if span1 = span2 then
      raise (TypeError [
        Text (Printf.sprintf "both endpoints of a channel are named `%s` in `%s`" name scope);
        Label (file1, span1, "the two endpoints need different names");
        Help "rename one of the two endpoints"])
    else
      raise (TypeError [
        Text (Printf.sprintf "%s `%s` is declared more than once in `%s`" kind1 name scope);
        Label (file1, span1, "first declared here");
        Label (file2, span2, "declared again here");
        Help (Printf.sprintf "rename or remove one of the two %ss" kind1)])
  in
  ignore (List.fold_left (fun seen (name, kind, file, span) ->
    match Utils.StringMap.find_opt name seen with
    | Some first -> report name first (kind, file, span); seen
    | None -> Utils.StringMap.add name (kind, file, span) seen
  ) Utils.StringMap.empty declared)

let channel_endpoints (channels : channel_def ast_node list) =
  List.concat_map (fun (ch : channel_def ast_node) ->
    [(ch.d.endpoint_left, "endpoint", None, ch.span); (ch.d.endpoint_right, "endpoint", None, ch.span)]) channels

(* Endpoints and registers of a process share one namespace. *)
let check_duplicate_names proc_name (header : (string option * endpoint_def ast_node) list) (body : proc_def_body) =
  check_distinct proc_name
    (List.map (fun (file, (ep : endpoint_def ast_node)) -> (ep.d.name, "endpoint", file, ep.span)) header
     @ channel_endpoints body.channels
     @ List.map (fun (reg : reg_def ast_node) -> (reg.d.name, "register", None, reg.span)) body.regs)

let check_duplicate_pool_names (pool : interface_pool_def) =
  check_distinct pool.pool_id (channel_endpoints pool.pool_channels);
  check_distinct pool.pool_id
    (List.map (fun (m : interface_mem_def ast_node) -> (m.d.inf_mem_id, "member", None, m.span)) pool.interface_members)

(** Check AST for well-formedness *)
let syntax_tree_precheck (_config : Config.compile_config) cunit =
  (* just check if the channel definitions have well-formed sync modes *)
  List.iter (fun cc ->
    let msg_set = ref Utils.StringSet.empty in
    List.iter (fun (msg : message_def) ->
      if Utils.StringSet.mem msg.name !msg_set then
        raise (Except.TypeError [Text "Duplicate message!"; Except.codespan_local msg.span])
      else (
        msg_set := Utils.StringSet.add msg.name !msg_set
      )
    ) cc.messages;
    List.iter (fun (msg : message_def) ->
      List.iter (fun {lifetime = lt_d; _} ->
        match lt_d.e with
        | `Cycles _ | `Eternal -> ()
        | `Message_with_offset (msg_name, _, _) ->
          if not @@ Utils.StringSet.mem msg_name !msg_set then
            raise (Except.TypeError [Text "Undefined message specified in delay pattern!"; Except.codespan_local msg.span])
      ) msg.sig_types;
      let check_dependent_msg msg_name =
        if msg_name = msg.name then
          raise (Except.TypeError [Text "Self-referential dependent sync mode is not allowed!"; Except.codespan_local msg.span]);
        if not @@ Utils.StringSet.mem msg_name !msg_set then
          raise (Except.TypeError [Text "Undefined message specified in dynamic sync mode!"; Except.codespan_local msg.span])
      in
      match msg.send_sync, msg.recv_sync with
      | Static (o_n, n), Static (o_m, m) ->
        if n <> m || o_n <> o_m then (* the cycle counts on both sides must be equal *)
          raise (Except.TypeError [Text "Static sync mode must be symmetric!"; Except.codespan_local msg.span])
      | Static _, Dependent (msg_name, _)
      | Dependent (msg_name, _), Static _
      | Dynamic, Dependent (msg_name, _) ->
        check_dependent_msg msg_name
      | Dependent _, Dynamic ->
        raise (Except.TypeError [Text "Dependent sync mode cannot be mixed with other sync mode!"; Except.codespan_local msg.span])
      | Dependent (msg1, n1), Dependent (msg2, n2) ->
        if msg1 <> msg2 || n1 <> n2 then
          raise (Except.TypeError [Text "Dependent sync mode must be symmetric!"; Except.codespan_local msg.span]);
        check_dependent_msg msg1
      | _ -> ()
    ) cc.messages
  ) cunit.channel_classes;
  List.iter (fun (sd : session_def ast_node) -> check_blocking_else sd.d.body.span sd.d.body.d) cunit.session_defs;
  List.iter (fun (pool : interface_pool_def ast_node) ->
    check_duplicate_pool_names pool.d;
    List.iter (fun (m : interface_mem_def ast_node) ->
      Option.iter (check_blocking_else m.span) m.d.interface_def) pool.d.interface_members) cunit.pools
