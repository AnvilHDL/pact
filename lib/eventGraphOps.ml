open EventGraph


let lifetime_const current = {live = current; dead = [(current, `Eternal)]}
let lifetime_immediate current = {live = current; dead = [(current, `Cycles 1)]}

let full_reg_range regname size =
  {
    subreg_name = regname;
    subreg_range_interval = (Const 0, size)
  }

let sub_reg_range regname offset len =
  {
    subreg_name = regname;
    subreg_range_interval = (Const offset, len)
  }
  
let subreg_ranges_possibly_intersect r1 r2 =
  r1.subreg_name = r2.subreg_name &&
    (match fst r1.subreg_range_interval, fst r2.subreg_range_interval with
    | Const n1, Const n2 ->
      let end1 = n1 + (snd r1.subreg_range_interval)
      and end2 = n2 + (snd r2.subreg_range_interval) in
      end2 > n1 && end1 > n2
    | _ -> true
    )

let print_graph (g: event_graph) out =
  List.iter (fun ev ->
    (match ev.origin with
     | Some o -> Printf.fprintf out "> %d is the %s on line %d\n" ev.id o.what o.where.st.pos_lnum
     | None -> ());
    let rec src_string src =
      (
    match src with
    | `Later (e1, e2) -> Printf.fprintf out "> %d: later %d %d\n" ev.id e1.id e2.id
    | `Seq (ev', a) ->
      let c = match a with
      | `Cycles n -> Printf.sprintf "C %d" n
      | `Send _ -> "S"
      | `Recv _ -> "R"
      | `Choice _-> "IC"
      in
      Printf.fprintf out "> %d: seq %d %s\n" ev.id ev'.id c
    | `Branch (ev', _) -> Printf.fprintf out "> %d: branch %d\n" ev.id ev'.id
    | `Root None -> Printf.fprintf out "> %d: root\n" ev.id
    | `Root (Some (ev', br_side_info)) ->
        Printf.fprintf out "> %d: branch-root %d %d\n" ev.id br_side_info.branch_side_sel ev'.id
    | `Recurse (source, id) ->
        src_string source;
        Printf.fprintf out "> %d: recurse id:%d\n" ev.id id
    | `Select (e, msg_group) ->
        Printf.fprintf out "> %d: select %d with msg group %s\n" ev.id e.id (String.concat ";" (List.map Lang.string_of_msg_spec msg_group))
    | `SelectJoin join_info ->
        Printf.fprintf out "> %d: select join with parent %d, join roots [%s], join nodes [%s]\n" ev.id join_info.join_parent.id
          (String.concat ";" (List.map (fun e -> string_of_int e.id) join_info.join_roots))
          (String.concat ";" (List.map (fun e -> string_of_int e.id) join_info.join_nodes))
      )
    in
    src_string ev.source
  ) g.events

let print_dot_graph g out =
  Printf.fprintf out "// BEGIN GRAPH IN DOT FORMAT\n";
  Printf.fprintf out "// can render to PDF with 'dot -Tpdf -O <filename>'\n";
  Printf.fprintf out "digraph {\n";
  let ev_node_name ev = Printf.sprintf "event%d" ev.id in
  let print_edge e1 e2 label =
    Printf.fprintf out "  %s -> %s [label = \"%s\"];\n"
      (ev_node_name e1)
      (ev_node_name e2)
      label
  in
  List.iter (fun ev ->
    if ev.is_loop_terminal then
      Printf.fprintf out "  %s [peripheries=2];\n" @@ ev_node_name ev
    else if ev.is_recurse then
      Printf.fprintf out "  %s [style=dashed];\n" @@ ev_node_name ev;
    let rec print_src_edge src =
    (
      match src with
    | `Later (e1, e2) ->
      print_edge e1 ev "L";
      print_edge e2 ev "L"
    | `Seq (ev', a) ->
      let label = match a with
      | `Cycles n -> Printf.sprintf "#%d" n
      | `Send _ -> "S"
      | `Recv _ -> "R"
      | `Choice _ -> "IC"
      in
      print_edge ev' ev label
    | `Branch (_, br_info) ->
      List.iter (fun e ->
        print_edge e ev "B"
      ) br_info.branches_val
    | `Root None -> ()
    | `Root (Some (ev', br_side_info)) ->
      let ev_has_imm_act = List.find_opt (fun a ->
        match a.Lang.d with
        | ImmediateRecv _ | ImmediateSend _ -> true
        | _ -> false
      ) ev.actions in
      (
        match ev_has_imm_act with
        | Some act ->
          let act_string =
            match act.Lang.d with
            | ImmediateRecv (ms, _) -> (Lang.string_of_msg_spec ms)^"?"
            | ImmediateSend (ms, _, _) -> (Lang.string_of_msg_spec ms)^"!"
            | _ -> failwith "Unexpected action"
          in
          print_edge ev' ev act_string
        | None -> print_edge ev' ev @@ string_of_int br_side_info.branch_side_sel
      )
    | `Recurse (source, id) ->
      print_src_edge source;
      let rec_ev = List.find (fun e -> e.id = id) g.events in
      print_edge rec_ev ev ("ϵ")
    | `Select (e, msg_group) ->
      print_edge e ev (Printf.sprintf "?{%s}" (String.concat ";" (List.map Lang.string_of_msg_spec msg_group)))
    | `SelectJoin join_info ->
      List.iter (fun e ->
        print_edge e ev "?J"
      ) join_info.join_nodes
    ) in
    print_src_edge ev.source
  ) g.events;
  Printf.fprintf out "}\n";
  Printf.fprintf out "// END GRAPH IN DOT FORMAT\n"


let print_graph_with_session_types g out =
  Printf.fprintf out "// BEGIN GRAPH WITH SESSION TYPES IN DOT FORMAT\n";
  Printf.fprintf out "// can render to PDF with 'dot -Tpdf -O <filename>'\n";
  Printf.fprintf out "digraph {\n";
  let escape_dot_string s =
    String.concat "" (List.map (fun c ->
      match c with
      | '"' -> "\\\""
      | '\\' -> "\\\\"
      | _ -> String.make 1 c
    ) (List.of_seq (String.to_seq s)))
  in
  let ev_node_name ev =
    match ev.session_type with
    | Some session_type ->
      Printf.sprintf "\"event%d\\n(%s)\""
        ev.id (escape_dot_string (Lang.string_of_protocol session_type.d))
    | None ->
      Printf.sprintf "\"event%d\\n($)\"" ev.id
  in
  let print_edge e1 e2 label =
    Printf.fprintf out "  %s -> %s [label = \"%s\"];\n"
      (ev_node_name e1)
      (ev_node_name e2)
      label
  in
  List.iter (fun ev ->
    if ev.is_loop_terminal then
      Printf.fprintf out "  %s [peripheries=2];\n" @@ ev_node_name ev;
   let rec print_src_edge src =
    (
      match src with
    | `Later (e1, e2) ->
      print_edge e1 ev "L";
      print_edge e2 ev "L"
    | `Seq (ev', a) ->
      let label = match a with
      | `Cycles n -> Printf.sprintf "#%d" n
      | `Send _ -> "S"
      | `Recv _ -> "R"
      | `Choice _ -> "IC"
      in
      print_edge ev' ev label
    | `Branch (_, br_info) ->
      List.iter (fun e ->
        print_edge e ev "B"
      ) br_info.branches_val
    | `Root None -> ()
    | `Root (Some (ev', br_side_info)) ->
      let ev_has_imm_act = List.find_opt (fun a ->
        match a.Lang.d with
        | ImmediateRecv _ | ImmediateSend _ -> true
        | _ -> false
      ) ev.actions in
      if Option.is_some ev_has_imm_act then
        print_edge ev' ev "Imm"
      else
      print_edge ev' ev @@ string_of_int br_side_info.branch_side_sel
    | `Recurse (source, id) ->
      print_src_edge source;
      let rec_ev = List.find (fun e -> e.id = id) g.events in
      print_edge rec_ev ev ("ϵ")
    | `Select (e, msg_group) ->
      print_edge e ev (Printf.sprintf "?{%s}" (String.concat ";" (List.map Lang.string_of_msg_spec msg_group)))
    | `SelectJoin join_info ->
      List.iter (fun e ->
        print_edge e ev "?J"
      ) join_info.join_nodes
    ) in
    print_src_edge ev.source
  ) g.events;
  Printf.fprintf out "}\n";
  Printf.fprintf out "// END GRAPH WITH SESSION TYPES IN DOT FORMAT\n"

let find_last_event g =
  List.find (
    fun e ->
      e.is_loop_terminal
  ) g.events

let msg_op_phrase op (m : Lang.message_specifier) (kind : Lang.handshake_kind) =
  let prefix = match kind with Lang.Instant -> "i" | Lang.Blocking -> "" in
  Printf.sprintf "`%s%s %s.%s`" prefix op m.endpoint m.msg

let cycles_phrase n = if n = 1 then "1 cycle" else Printf.sprintf "%d cycles" n

let rec describe_event (ev : event) =
  match ev.origin with
  | Some o -> Printf.sprintf "the %s on line %d" o.what o.where.st.pos_lnum
  | None -> describe_source ev.source

and describe_source (src : event_source) =
  match src with
  | `Root None -> "the start of the loop iteration"
  | `Root (Some _) -> "the start of a branch"
  | `Branch _ | `SelectJoin _ -> "the end of a branch"
  | `Select _ -> "the start of an `offer` branch"
  | `Recurse (src', _) -> describe_source src'
  | `Seq (ev', `Cycles 0) -> describe_event ev'
  | `Seq (ev', `Cycles n) -> Printf.sprintf "%s after %s" (cycles_phrase n) (describe_event ev')
  | `Seq (_, `Send (m, k)) -> "the " ^ msg_op_phrase "send" m k
  | `Seq (_, `Recv (m, k)) -> "the " ^ msg_op_phrase "recv" m k
  | `Seq (_, `Choice _) -> "the choice of an `offer` branch"
  | `Later (e1, e2) ->
    let rec leaves (e : event) =
      match e.origin, e.source with
      | None, `Later (e1, e2) -> leaves e1 @ leaves e2
      | _ -> [e]
    in
    let names = leaves e1 @ leaves e2
      |> List.sort_uniq (fun (a : event) (b : event) -> compare a.id b.id)
      |> List.map describe_event
    in
    match List.rev names with
    | [] -> "an event"
    | [n] -> n
    | [b; a] -> Printf.sprintf "both %s and %s" a b
    | last :: rest -> Printf.sprintf "all of %s and %s" (String.concat ", " (List.rev rest)) last

let describe_pat_after (pat : Lang.delay_pat) at =
  match pat with
  | `Eternal -> "forever"
  | `Cycles 0 -> at
  | `Cycles n -> Printf.sprintf "%s after %s" (cycles_phrase n) at
  | `Message_with_offset (m, o, plus) ->
    let next = Printf.sprintf "the next `%s.%s` after %s" m.endpoint m.msg at in
    if o = 0 then next
    else Printf.sprintf "%s %s %s" (cycles_phrase o) (if plus then "after" else "before") next

let string_of_actions action = 
  match action with
  | DebugPrint _ -> "DebugPrint"
  | DebugFinish -> "DebugFinish"
  | RegAssign _ -> "RegAssign"
  | ImmediateRecv _ -> "ImmediateRecv"
  | ImmediateSend _ -> "ImmediateSend"


let print_paths paths = 

List.iter (fun p -> 
                      Printf.eprintf "Path: ";
                      List.iter (fun id -> Printf.eprintf "%d " id) p;
                      Printf.eprintf "\n"
                    ) paths
