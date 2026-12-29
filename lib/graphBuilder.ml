open EventGraph
open EventGraphOps
open Lang
open GraphBuildContext
open DataTypeCheck

type build_context = Typing.build_context
module BuildContext = Typing.BuildContext

let unwrap_or_err err_msg err_span opt =
  match opt with
  | Some d -> d
  | None -> raise (event_graph_error_default err_msg err_span)

(* Records what reaches [ev] in the source, unless it is already known. *)
let set_origin (ev : event) what span =
  if Option.is_none ev.origin then ev.origin <- Some {what; where = span}

(* Warning for reading part of [reg] at a position known only at run time. *)
let dynamic_index_warning reg span =
  Except.warn [
    Text (Printf.sprintf "`%s` is read at a position known only at run time" reg);
    Label (None, span, "the index is not a constant");
    Note (Printf.sprintf "the compiler cannot tell which part of `%s` is read, so all of `%s` counts as in use while the value is needed" reg reg)
  ]

(* Waits for [e1] before [e2], which never runs if [e1] always ends in [recurse]. *)
let wait_for graph (ctx : build_context) (td1 : node_data) (e1 : expr_node) (e2 : expr_node) =
  let rec first_step (e : expr_node) = match e.d with Wait (e', _) -> first_step e' | _ -> e in
  let rec last_step (e : expr_node) = match e.d with Wait (_, e') -> last_step e' | _ -> e in
  if td1.ld.lt.live.is_recurse then begin
    let open Except in
    (* A [loop] body is followed by an implicit [recurse] with no span. *)
    raise (TypeError (
      if e2.span = code_span_dummy then [
        Text "the loop body never finishes, so the loop never starts again";
        Label (None, (last_step e1).span, "this always ends in a `recurse`, so it never finishes");
        Note "a `loop` starts again only when its body finishes";
        Help "give this a path that finishes without `recurse`, or remove the `rec` block and let the loop repeat its body"
      ] else [
        Text "code after `>>` is never reached";
        Label (None, e1.span, "this always ends in a `recurse`, so it never finishes");
        Label (None, (first_step e2).span, "so this never runs");
        Help "move this code to where it should run, or give the code before it a path that finishes without `recurse`"
      ]))
  end;
  BuildContext.wait graph ctx td1.ld.lt.live (first_step e2).span

(* Each pass through [rec id] must take a cycle before [recurse id] at [current]. *)
let check_recursion_delay graph id entry_id (current : event) span =
  match Typing.lookup_event graph entry_id with
  | None -> ()
  | Some entry ->
    let module IntTbl = Hashtbl.Make (Int) in
    let dists = GraphAnalysis.event_min_distance_with_later graph.events entry entry in
    if IntTbl.find_opt dists current.id = Some 0 then
      raise (Except.TypeError [
        Text (Printf.sprintf "`rec %s` can repeat in 0 cycles" id);
        Label (None, span, Printf.sprintf "this `recurse %s` can run in the same cycle `rec %s` starts" id id);
        Note (Printf.sprintf "each pass through `rec %s` must take at least one cycle" id);
        Help (Printf.sprintf "add a delay such as `cycle 1` before `recurse %s`; `send` and `recv` can complete in the cycle they start, so they do not guarantee one" id)
      ])

let register_names (graph : event_graph) =
  Utils.StringMap.bindings graph.regs |> List.map (fun (name, _) -> (name, "register"))

let value_names (ci : cunit_info) (ctx : build_context) =
  (Utils.StringMap.bindings ctx.cg_lt_ctx |> List.map (fun (name, _) -> (name, "value")))
  @ List.map (fun (m : macro_def) -> (m.id, "constant")) ci.macro_defs

(* Error for reading or assigning [ident] as a register when it is not one. *)
let not_a_register (graph : event_graph) (ci : cunit_info) (ctx : build_context) ~reading ident span =
  let open Except in
  let action = if reading then "`*` reads a register" else "`set` assigns to a register" in
  let msg = match Typing.context_lookup ctx.cg_lt_ctx ident with
    | Some binding ->
      [
        Text (Printf.sprintf "`%s` is not a register" ident);
        Label (None, span, Printf.sprintf "%s, but `%s` is a value" action ident);
        Label (None, binding.binding_def_span, Printf.sprintf "`%s` is bound here" ident);
        if reading then
          Help (Printf.sprintf "use the value directly by writing `%s` instead of `*%s`" ident ident)
        else
          Help "a value cannot change once it is bound; declare a register with `reg` to hold state that changes"
      ]
    | None when List.exists (fun (m : macro_def) -> m.id = ident) ci.macro_defs ->
      [
        Text (Printf.sprintf "`%s` is not a register" ident);
        Label (None, span, Printf.sprintf "%s, but `%s` is a constant" action ident);
      ]
      @ (if reading then [Help (Printf.sprintf "use the constant directly by writing `%s` instead of `*%s`" ident ident)] else [])
    | None ->
      Text (Printf.sprintf "no register named `%s`" ident) :: codespan_local span
      :: did_you_mean ident (register_names graph)
  in
  raise (EventGraphError msg)

(* Error for an identifier that names no value in scope. *)
let unknown_value (graph : event_graph) (ci : cunit_info) (ctx : build_context) ident span =
  let open Except in
  let msg =
    if Utils.StringMap.mem ident graph.regs then
      [
        Text (Printf.sprintf "register `%s` is read without `*`" ident);
        Label (None, span, "registers are read with `*`");
        Help (Printf.sprintf "write `*%s` to read the current value of the register" ident)
      ]
    else
      Text (Printf.sprintf "no value named `%s` in this scope" ident) :: codespan_local span
      :: did_you_mean ident (value_names ci ctx @ register_names graph)
  in
  raise (EventGraphError msg)

(* Infers the parameters of a type from pairs of declared and actual data types. *)
let infer_params (ci : cunit_info) (td : type_def) (pairs : (data_type * data_type) list) ~what span : param_value list =
  let bindings = Hashtbl.create 4 in
  let is_param kind name = List.exists (fun (p : param) -> p.param_name = name && p.param_ty = kind) td.params in
  let rec unify (decl : data_type) (actual : data_type) =
    match decl, actual with
    | `Named (p, []), _ when is_param TypeParam p ->
      if not (Hashtbl.mem bindings p) then Hashtbl.add bindings p (TypeParamValue actual)
    | `Array (d, n), `Array (a, ParamEnv.Concrete k) ->
      (match n with
       | ParamEnv.Param p when is_param IntParam p ->
         if not (Hashtbl.mem bindings p) then Hashtbl.add bindings p (IntParamValue k)
       | _ -> ());
      unify d a
    | `Tuple ds, `Tuple acts when List.length ds = List.length acts -> List.iter2 unify ds acts
    | _ -> ()
  in
  List.iter (fun (decl, actual) -> unify decl (DTypeCheck.normalize ci.typedefs ci.macro_defs actual)) pairs;
  List.map (fun (p : param) ->
    match Hashtbl.find_opt bindings p.param_name with
    | Some v -> v
    | None ->
      raise (Except.TypeError [
        Text (Printf.sprintf "cannot infer parameter `%s` of `%s`" p.param_name td.name);
        Label (None, span, what);
        Help (Printf.sprintf "state the type, e.g. `let x : %s<...> = ...` or `<(...)::%s<...>>`" td.name td.name)
      ])
  ) td.params

(* Infers the parameters of a struct type from the types of its field values. *)
let infer_record_params (ci : cunit_info) (td : type_def) (fields : (identifier * data_type) list) span : param_value list =
  let pairs = match td.body with
    | `Record decl_fields ->
      List.filter_map (fun {d = (name, decl); _} ->
        Option.map (fun actual -> (decl, actual)) (List.assoc_opt name fields)) (List.rev decl_fields)
    | _ -> [] in
  infer_params ci td pairs ~what:"the field values do not determine it" span

(* Expected type of the constructor expression about to be lowered, if known. *)
let construct_hint : data_type option ref = ref None

(* Passes the expected type to a constructor expression. *)
let hint_construct (expected : data_type option) (e : expr_node) =
  match e.d with Construct _ -> construct_hint := expected | _ -> ()

let side_name = function Left -> "left" | Right -> "right"

(* Joins names as "`a`, `b` and `c`". *)
let code_list names =
  let quoted = List.map (fun n -> "`" ^ n ^ "`") names in
  match List.rev quoted with
  | [] -> ""
  | [n] -> n
  | last :: rest -> String.concat ", " (List.rev rest) ^ " and " ^ last

(* The definition of the message [msg_spec] as seen from this process. *)
let message_of (graph : event_graph) (ci : cunit_info) (msg_spec : message_specifier) span =
  let open Except in
  let fail msg = raise (EventGraphError msg) in
  let ep_name = msg_spec.endpoint in
  match MessageCollection.lookup_endpoint graph.messages ep_name with
  | None ->
    let endpoints = List.map (fun (ep : endpoint_def) -> (ep.name, "endpoint"))
        (graph.messages.endpoints @ graph.messages.args) in
    fail (Text (Printf.sprintf "no endpoint named `%s`" ep_name) :: codespan_local span
          :: did_you_mean ep_name endpoints)
  | Some ep when ep.foreign ->
    let spawn_label = List.find_opt (fun (sp : spawn_def ast_node) ->
        List.mem ep.name (Lang.preprocess_ep_spawn_args sp.d.params)) graph.spawns
      |> Option.map (fun (sp : spawn_def ast_node) ->
        Label (None, sp.span, Printf.sprintf "`%s` is passed to `%s` here" ep_name sp.d.proc))
      |> Option.to_list
    in
    fail ([
      Text (Printf.sprintf "endpoint `%s` cannot be used in this process" ep_name);
      Label (None, span, Printf.sprintf "`%s` is used here" ep_name)
    ] @ spawn_label @ [Note "an endpoint passed to `spawn` belongs to the spawned process"])
  | Some ep ->
    let cc = MessageCollection.lookup_channel_class ci.channel_classes ep.channel_class in
    match cc, MessageCollection.lookup_message graph.messages msg_spec ci.channel_classes with
    | Some cc, None when not (List.exists (fun (m : message_def) -> m.name = msg_spec.msg) cc.messages) ->
      let names = List.map (fun (m : message_def) -> m.name) cc.messages in
      let hint = match did_you_mean msg_spec.msg (List.map (fun n -> (n, "message")) names) with
        | [] when names = [] -> [Note (Printf.sprintf "`%s` has no messages" cc.name)]
        | [] -> [Note (Printf.sprintf "the messages of `%s` are %s" cc.name (code_list names))]
        | h -> h
      in
      fail (Text (Printf.sprintf "channel class `%s` has no message `%s`" cc.name msg_spec.msg)
            :: Label (None, span, Printf.sprintf "`%s` is an endpoint of `%s`" ep_name cc.name)
            :: hint)
    | _, Some msg -> msg
    | _ -> fail [Text (Printf.sprintf "invalid message `%s.%s`" ep_name msg_spec.msg); codespan_local span]

(* Error for indexing a value of type [dtype] with [idx]. *)
let bad_index (ci : cunit_info) (dtype : data_type) (idx : index) span =
  let open Except in
  let msg = match TypedefMap.data_type_name_resolve ci.typedefs dtype, idx with
    | Some (`Array _), Range _ ->
      [
        Text "the size of a range index must be an integer literal";
        codespan_local span;
        Help "a range is written as `start +: size`, e.g. `a[i +: 4]`"
      ]
    | _ ->
      [
        Text (Printf.sprintf "cannot index a value of type `%s`" (string_of_data_type dtype));
        codespan_local span;
        Note "only arrays can be indexed"
      ]
  in
  raise (EventGraphError msg)

(* Error for accessing [field] of a value of type [dtype] that has no such field. *)
let bad_field (ci : cunit_info) (dtype : data_type) field span =
  let open Except in
  let type_s = string_of_data_type dtype in
  let msg = match TypedefMap.data_type_name_resolve ci.typedefs dtype with
    | Some (`Record fields) ->
      let names = List.map (fun ({d = (n, _); _} : (identifier * data_type) ast_node) -> n) fields in
      let hint = match did_you_mean field (List.map (fun n -> (n, "field")) names) with
        | [] -> [Note (Printf.sprintf "the fields of `%s` are %s" type_s (code_list names))]
        | h -> h
      in
      Text (Printf.sprintf "type `%s` has no field `%s`" type_s field) :: codespan_local span :: hint
    | _ ->
      [
        Text (Printf.sprintf "type `%s` has no fields" type_s);
        codespan_local span;
        Note "only structs have fields"
      ]
  in
  raise (EventGraphError msg)

(* Reports a send or receive of [msg_spec] on the endpoint that cannot do it. *)
let check_direction (graph : event_graph) (ci : cunit_info) (msg_spec : message_specifier) (msg : message_def) (dir : message_direction) span =
  if msg.dir <> dir then (
    let open Except in
    let ep = MessageCollection.lookup_endpoint graph.messages msg_spec.endpoint |> Option.get in
    let (verb, opposite) = match dir with Out -> ("send", "receives") | Inp -> ("receive", "sends") in
    let declared_receiver =
      MessageCollection.lookup_channel_class ci.channel_classes ep.channel_class
      |> Fun.flip Option.bind (fun (cc : channel_class_def) ->
          List.find_opt (fun (m : message_def) -> m.name = msg_spec.msg) cc.messages)
      |> Option.map (fun (m : message_def) -> if m.dir = Inp then Left else Right)
    in
    let declared_note = match declared_receiver with
      | Some r ->
        let other = if r = Left then Right else Left in
        [Note (Printf.sprintf "`%s` is declared `%s` in `%s`, so the %s endpoint sends it and the %s endpoint receives it"
          msg_spec.msg (side_name r) ep.channel_class (side_name other) (side_name r))]
      | None -> []
    in
    let other_help = match ep.opp with
      | Some o when MessageCollection.endpoint_owned graph.messages o ->
        [Help (Printf.sprintf "use `%s`, the other endpoint of this channel, to %s `%s`" o verb msg_spec.msg)]
      | _ -> []
    in
    raise (EventGraphError (
      [
        Text (Printf.sprintf "cannot %s `%s` on `%s`" verb msg_spec.msg msg_spec.endpoint);
        Label (None, span, Printf.sprintf "`%s` %s `%s`" msg_spec.endpoint opposite msg_spec.msg)
      ]
      @ declared_note
      @ [Note (Printf.sprintf "`%s` is the %s endpoint" msg_spec.endpoint (side_name ep.dir))]
      @ other_help))
  )

(* Offer arms never wait themselves: a blocking offer is
   mu X . offer(instantaneous arms) else { cycle 1 >> X }, and the choice's own
   wait realises that retry. *)
let instant_offer_atom = function
  | OfferSend sp -> OfferSend { sp with send_handshake = Instant }
  | OfferRecv (id, rp) -> OfferRecv (id, { rp with recv_handshake = Instant })
  | OfferWildcard -> OfferWildcard

let offer_retry_counter = ref 0

(* Names offers whose match reads the arms taken; stable across optimisation. *)
let offer_match_counter = ref 0
let offer_match_tag () = incr offer_match_counter; !offer_match_counter

(* A blocking offer is mu X . offer(instantaneous B) else { cycle 1 >> X }.
   Returns the arms with that else arm added and the name X, or [None] if the
   offer is not blocking. Blocking offers cannot have their own else arm. *)
let desugar_blocking_offer (span : code_span) arms =
  let kinds = List.concat_map (fun (arm, _) ->
    let of_atom = function
      | OfferSend sp -> [sp.send_handshake]
      | OfferRecv (_, rp) -> [rp.recv_handshake]
      | OfferWildcard -> []
    in
    match arm with
    | OfferAtom a -> of_atom a
    | OfferConjunction atoms -> List.concat_map of_atom atoms) arms in
  if kinds = [] || List.mem Instant kinds then None
  else begin
    incr offer_retry_counter;
    let x = Printf.sprintf "__offer_retry_%d" !offer_retry_counter in
    let node d = { d; span } in
    let instant (arm, body) = match arm with
      | OfferAtom a -> (OfferAtom (instant_offer_atom a), body)
      | OfferConjunction atoms -> (OfferConjunction (List.map instant_offer_atom atoms), body)
    in
    let retry = node (Wait (node (Cycle 1), node (Recursor x))) in
    Some (List.map instant arms @ [ (OfferAtom OfferWildcard, retry) ], x)
  end

(* Whether a lowered branch ends by recursing rather than completing. *)
let ends_in_recursion (td : node_data) =
  td.ld.lt.live.is_recurse
  || (match td.ld.lt.live.source with `Recurse _ -> true | _ -> false)

(* Each non-wildcard atom of an offer arm: the operation as written, the
   message's span and the handshake kind. *)
let offer_arm_atoms (arm : offer_arm_type) =
  let of_atom = function
    | OfferSend sp ->
      [(msg_op_phrase "send" sp.send_msg_spec sp.send_handshake, sp.send_msg_span, sp.send_handshake)]
    | OfferRecv (_, rp) ->
      [(msg_op_phrase "recv" rp.recv_msg_spec rp.recv_handshake, rp.recv_msg_span, rp.recv_handshake)]
    | OfferWildcard -> []
  in
  match arm with
  | OfferAtom atom -> of_atom atom
  | OfferConjunction atoms -> List.concat_map of_atom atoms

let offer_arm_kinds (arm : offer_arm_type) : handshake_kind list =
  List.map (fun (_, _, kind) -> kind) (offer_arm_atoms arm)

(* The body of the [else] branch (or [#] arm) of an offer. *)
let offer_else_body (arms : (offer_arm_type * expr_node) list) =
  List.find_map (function (OfferAtom OfferWildcard, body) -> Some body | _ -> None) arms

(* The span of [kw] written at the start of [span]. *)
let keyword_span (span : code_span) kw =
  {span with ed = {span.st with pos_cnum = span.st.pos_cnum + String.length kw}}

(* The handshake kind of a construct: [Instant] if any branch is instantaneous
   (mixing is rejected separately), else [Blocking]. *)
let offer_construct_kind (arms : (offer_arm_type * 'a) list) : handshake_kind =
  if List.exists (fun (arm, _) -> List.mem Instant (offer_arm_kinds arm)) arms
  then Instant else Blocking

(* Blocking and instantaneous branches may not be mixed, and a blocking
   construct may not have an else branch. *)
let check_offer_arm_kinds (construct : string) (arms : (offer_arm_type * expr_node) list) =
  let atoms = List.concat_map (fun (arm, _) -> offer_arm_atoms arm) arms in
  let first kind = List.find_opt (fun (_, _, k) -> k = kind) atoms in
  match first Blocking, first Instant, offer_else_body arms with
  | Some (blocking, b_span, _), Some (instant, i_span, _), _ ->
    let labels = List.sort (fun (s1, _) (s2, _) -> compare s1.st.pos_cnum s2.st.pos_cnum)
      [(b_span, blocking ^ " can wait for many cycles"); (i_span, instant ^ " completes in the cycle it starts or not at all")] in
    raise (Except.TypeError (
      Except.Text (Printf.sprintf "an `%s` cannot mix blocking and instantaneous arms" construct)
      :: List.map (fun (span, text) -> Except.Label (None, span, text)) labels
      @ [Note (Printf.sprintf "an `%s` with `send`/`recv` arms waits until one of them can go through; with `isend`/`irecv` arms it decides in the cycle it starts" construct);
         Help "use `send`/`recv` in every arm, or `isend`/`irecv` in every arm"]))
  | Some (blocking, b_span, _), None, Some body ->
    raise (Except.TypeError [
      Text (Printf.sprintf "a blocking `%s` cannot have an `else` branch" construct);
      Label (None, b_span, Printf.sprintf "%s makes this `%s` wait until an arm can go through" blocking construct);
      Label (None, body.span, "so this branch would never run");
      Help (Printf.sprintf "remove the `else` branch, or use `isend`/`irecv` arms so the `%s` decides in the cycle it starts" construct)])
  | _ -> ()

(* In an xoffer only the chosen arm raises its handshake signal: valid for a
   send, which needs a ready port, and ack for a receive. *)
let check_xoffer_handshake (m : message_specifier) (def : message_def) phrase span =
  let conflict = match def.dir, def.handshake_mode with
    | Out, Some ValidAck -> Some ("valid/ready", "valid/ack", ">>")
    | Inp, Some ValidReady -> Some ("valid/ack", "valid/ready", "<<")
    | _ -> None
  in
  Option.iter (fun (needed, declared, annotation) ->
    raise (Except.TypeError [
      Text (Printf.sprintf "%s in an `xoffer` needs a %s message, but `%s` is declared %s" phrase needed m.msg declared);
      Label (None, span, "an `xoffer` raises the handshake signal only for the arm it picks");
      Note (Printf.sprintf "`%s` is declared %s with `%s` in its channel class" m.msg declared annotation);
      Help (Printf.sprintf "remove `%s` from `%s` so its handshake is chosen from how it is used" annotation m.msg)
    ])) conflict



let binop_td_const graph (ci:cunit_info) _ctx span op n td =
  let w = unwrap_or_err "Invalid value" span td.ld.w in
  let sz = TypedefMap.data_type_size ci.typedefs ci.macro_defs td.ld.dtype in
  let sz' = match op with
  | Add -> sz+1
  | Mul -> sz + Utils.int_log2 n
  | _ -> sz in
  let (wires', w') = if sz' > sz then
    let (wires', padding) = WireCollection.add_literal graph.thread_id
      ci.typedefs ci.macro_defs (Lang.WithLength (sz' - sz, 0)) graph.wires in
    WireCollection.add_concat graph.thread_id ci.typedefs ci.macro_defs [padding; w] wires'
  else (graph.wires, w) in
  let (wires'', wconst) = WireCollection.add_literal graph.thread_id
     ci.typedefs ci.macro_defs (WithLength (sz', n)) wires' in
  let (wires''', wres) = WireCollection.add_binary graph.thread_id ci.typedefs ci.macro_defs op w' (`Single wconst) wires'' in
  graph.wires <- wires''';
  {ld ={td.ld with w = Some wres; dtype = `Array (`Logic, ParamEnv.Concrete sz')}}


let binop_td_td graph (ci:cunit_info) ctx span op td1 td2 =
  let w1 = unwrap_or_err "Invalid value" span td1.ld.w in
  let w2 = unwrap_or_err "Invalid value" span td2.ld.w in
  let sz1 = TypedefMap.data_type_size ci.typedefs ci.macro_defs td1.ld.dtype
  and sz2 = TypedefMap.data_type_size ci.typedefs ci.macro_defs td2.ld.dtype in
  let sz' = match op with
  | Add -> (max sz1 sz2) +1
  | Mul -> sz1 + sz2
  | _ -> max sz1 sz2 in
  let (wires', w1') = if sz' > sz1 then
    let (wires', padding) = WireCollection.add_literal graph.thread_id
    ci.typedefs ci.macro_defs (Lang.WithLength (sz' - sz1, 0)) graph.wires in
    WireCollection.add_concat graph.thread_id ci.typedefs ci.macro_defs [padding; w1] wires'
  else (graph.wires, w1) in
  let (wires', w2') = if sz' > sz2 then
    let (wires', padding) = WireCollection.add_literal graph.thread_id
    ci.typedefs ci.macro_defs (Lang.WithLength (sz' - sz2, 0)) wires' in
    WireCollection.add_concat graph.thread_id ci.typedefs ci.macro_defs [padding; w2] wires'
  else (wires', w2) in
  let (wires', wres) = WireCollection.add_binary graph.thread_id ci.typedefs ci.macro_defs op w1' (`Single w2') wires' in
  graph.wires <- wires';
  let open Typing in
  let new_dtype = (`Array (`Logic, ParamEnv.Concrete sz')) in
  Typing.merged_data graph (Some wres) new_dtype ctx.current [td1.ld; td2.ld]


let rec lvalue_info_of graph (ci:cunit_info) ctx span lval =
  let binop_td_const = binop_td_const graph ci ctx span
  and binop_td_td = binop_td_td graph ci ctx span in
  match lval with
  | Reg ident ->
    let r = match Utils.StringMap.find_opt ident graph.regs with
      | Some r -> r
      | None -> not_a_register graph ci ctx ~reading:false ident span
    in
    let sz = TypedefMap.data_type_size ci.typedefs ci.macro_defs r.d_type in
    {
      lval_range = full_reg_range ident sz;
      lval_dtype = r.d_type
    }
  | Indexed (lval', idx) ->
    (* TODO: better code reuse *)
    let lval_info' = lvalue_info_of graph ci ctx span lval' in
    let (le', _len') = lval_info'.lval_range.subreg_range_interval in
    let (le, len, dtype) =
      TypedefMap.data_type_index ci.typedefs ci.macro_defs
        (construct_graphIR graph ci ctx)
        (binop_td_const Mul)
        lval_info'.lval_dtype idx
      |> (function Some x -> x | None -> bad_index ci lval_info'.lval_dtype idx span) in
    let le'_nd = MaybeConst.map (fun ld -> {ld}) le' in
    let le_n = MaybeConst.map (fun nd -> nd.ld)
      (MaybeConst.add (binop_td_const Add) (binop_td_td Add) le'_nd le)
    in
    {
      lval_range = {lval_info'.lval_range with subreg_range_interval = (le_n, len)};
      lval_dtype = dtype
    }
  | Indirected (lval', fieldname) ->
    let lval_info' = lvalue_info_of graph ci ctx span lval' in
    let (le', _len') = lval_info'.lval_range.subreg_range_interval in
    let (le, len, dtype) = TypedefMap.data_type_indirect ci.typedefs ci.macro_defs lval_info'.lval_dtype fieldname
      |> (function Some x -> x | None -> bad_field ci lval_info'.lval_dtype fieldname span) in
    let le'_nd = MaybeConst.map (fun ld -> {ld}) le' in
    let le_n = MaybeConst.map (fun nd -> nd.ld)
      (MaybeConst.add_const le (binop_td_const Add) le'_nd)
    in
    {
      lval_range = {lval_info'.lval_range with subreg_range_interval = (le_n, len)};
      lval_dtype = dtype
    }

and construct_graphIR (graph : event_graph) (ci : cunit_info)
                    (ctx : build_context) (e : expr_node) : node_data =
  let td = construct_graphIR_untraced graph ci ctx e in
  SessionTrace.record e.span ctx.current td.ld.lt.live;
  td

and construct_graphIR_untraced (graph : event_graph) (ci : cunit_info)
                    (ctx : build_context) (e : expr_node) : node_data =
  let binop_td_const = binop_td_const graph ci ctx
  and _binop_td_td = binop_td_td graph ci ctx in
  let wildcard_msg_spec = {endpoint = "*"; msg = "*"} in
  let is_wildcard_atom = function
    | OfferWildcard -> true
    | OfferSend _ | OfferRecv _ -> false
  in
  let is_wildcard_arm = function
    | OfferAtom OfferWildcard -> true
    | OfferAtom (OfferSend _ | OfferRecv _) | OfferConjunction _ -> false
  in
  let offer_msg_spec_of_atom = function
    | OfferSend send_pack -> send_pack.send_msg_spec
    | OfferRecv (_, recv_pack) -> recv_pack.recv_msg_spec
    | OfferWildcard -> wildcard_msg_spec
  in
  let offer_atoms_of_arm = function
    | OfferAtom OfferWildcard -> []
    | OfferAtom atom -> [atom]
    | OfferConjunction atoms ->
        (* The grammar gives conjunctions at least one atom and no wildcard. *)
        if atoms = [] || List.exists is_wildcard_atom atoms then
          raise (Except.internal_error "malformed conjunctive offer arm");
        atoms
  in
  let offer_msg_group_of_arm arm =
    if is_wildcard_arm arm then [wildcard_msg_spec]
    else List.map offer_msg_spec_of_atom (offer_atoms_of_arm arm)
  in
  let lookup_offer_msg_defs msg_group =
    List.map (fun msg_spec ->
      message_of graph ci msg_spec e.span
    ) msg_group
  in
  let combine_wires op err_msg = function
    | [] -> raise (event_graph_error_default err_msg e.span)
    | hd :: tl ->
        List.fold_left (fun acc w ->
          let wires, new_w =
            WireCollection.add_binary graph.thread_id ci.typedefs ci.macro_defs op acc (`Single w) graph.wires
          in
          graph.wires <- wires;
          new_w
        ) hd tl
  in
  let literal_logic value =
    let wires, w = WireCollection.add_literal graph.thread_id ci.typedefs ci.macro_defs (WithLength (1, value)) graph.wires in
    graph.wires <- wires;
    w
  in
  let readiness_wire_of_msg (msg_spec, msg_def) =
    if msg_def.dir = Inp then
      let wires, msg_valid_port = WireCollection.add_msg_valid_port graph.thread_id ci.typedefs msg_spec graph.wires in
      graph.wires <- wires;
      msg_valid_port
    else if msg_def.handshake_mode <> Some Lang.ValidReady then
      let wires, msg_ack_port = WireCollection.add_msg_ack_port graph.thread_id ci.typedefs msg_spec graph.wires in
      graph.wires <- wires;
      msg_ack_port
    else
      let wires, msg_ready_port = WireCollection.add_msg_ready_port graph.thread_id ci.typedefs msg_spec graph.wires in
      graph.wires <- wires;
      msg_ready_port
  in
  let readiness_wire_of_group msg_defs =
    msg_defs
    |> List.map readiness_wire_of_msg
    |> combine_wires And "Conjunctive offer arm must contain at least one message"
  in
  let negated_any_wire wires =
    let any_wire =
      match wires with
      | [] -> literal_logic 0
      | _ -> combine_wires Or "Cannot build offer wildcard condition without arm wires" wires
    in
    let wires, not_w = WireCollection.add_unary graph.thread_id ci.typedefs Not any_wire graph.wires in
    graph.wires <- wires;
    not_w
  in
  (* Arms are lowered as instantaneous, so messages name the kind written. *)
  let offer_kw, offer_kind = match e.d with
    | XOffer (arms, _, _) -> ("`xoffer`", offer_construct_kind arms)
    | Offer arms | OfferMatch (arms, _) -> ("`offer`", offer_construct_kind arms)
    | _ -> ("`offer`", Blocking)
  in
  let lower_offer_atom_from_root ctx_root ctx_bindings atom =
    match atom with
    | OfferSend send_pack ->
        let msg = message_of graph ci send_pack.send_msg_spec e.span in
        check_direction graph ci send_pack.send_msg_spec msg Out e.span;
        let msg_dtype = (List.hd msg.sig_types).dtype in
        hint_construct (Some msg_dtype) send_pack.send_data;
        let td_data = construct_graphIR graph ci ctx_root send_pack.send_data in
        let err_string = DTypeCheck.fmt_send send_pack.send_msg_spec in
        check_dtype err_string (Some msg_dtype) td_data.ld.dtype e.span ci.weak_typecasts ci.typedefs ci.macro_defs;
        let ntd = Typing.send_msg_data graph send_pack.send_msg_spec send_pack.send_handshake ctx_root.current in
        set_origin ntd.ld.lt.live
          (msg_op_phrase "send" send_pack.send_msg_spec offer_kind ^ " in the " ^ offer_kw) send_pack.send_msg_span;
        ctx_root.current.sustained_actions <-
          ({until = ntd.ld.lt.live; ty = EventGraph.Send (send_pack.send_msg_spec, td_data.ld, send_pack.send_handshake)} |> tag_with_span e.span)::ctx_root.current.sustained_actions;
        (ctx_bindings, ntd.ld.lt.live, None)
    | OfferRecv (id, recv_pack) ->
        let msg = message_of graph ci recv_pack.recv_msg_spec e.span in
        check_direction graph ci recv_pack.recv_msg_spec msg Inp e.span;
        let wires, w = WireCollection.add_msg_port graph.thread_id ci.typedefs ci.macro_defs recv_pack.recv_msg_spec 0 msg graph.wires in
        graph.wires <- wires;
        let ntd = Typing.recv_msg_data graph w recv_pack.recv_msg_spec msg recv_pack.recv_handshake ctx_root.current in
        set_origin ntd.ld.lt.live
          (msg_op_phrase "recv" recv_pack.recv_msg_spec offer_kind ^ " in the " ^ offer_kw) recv_pack.recv_msg_span;
        ctx_root.current.sustained_actions <-
          ({until = ntd.ld.lt.live; ty = EventGraph.Recv (recv_pack.recv_msg_spec, recv_pack.recv_handshake)} |> tag_with_span e.span)::ctx_root.current.sustained_actions;
        (BuildContext.add_binding ctx_bindings id ntd.ld recv_pack.recv_msg_span, ntd.ld.lt.live,
         Some (id, ntd.ld, recv_pack.recv_msg_span))
    | OfferWildcard ->
        raise (Except.internal_error "a wildcard offer arm lowered as a message action")
  in
  let later_events = function
    | [] -> raise (Except.internal_error "an offer arm with no action")
    | hd :: tl ->
        List.fold_left (fun acc ev ->
          if acc.is_recurse || ev.is_recurse then
            raise (Except.internal_error "a message in a conjunctive offer arm never completes");
          Typing.event_create graph (`Later (acc, ev))
        ) hd tl
  in
  (* Branch on exactly the offer arms taken, which the join records. *)
  let lower_offer_match ctx (offer_td : node_data) (join : event)
      (arm_groups : message_specifier list list) cases =
    (match check_offer_match_cases arm_groups cases with
     | Some (err, case) ->
       let label = match case with
         | Some (text, (body : expr_node)) -> Except.Label (None, body.span, text)
         | None -> Except.Label (None, keyword_span e.span "offer", "this offer can take any combination of its arms")
       in
       let arms = List.map (fun g -> "`" ^ string_of_offer_case g ^ "`") arm_groups in
       let both = match arm_groups with
         | [g1; g2] -> Printf.sprintf ", so `%s` is the case where both are taken" (string_of_offer_case (g1 @ g2))
         | g1 :: g2 :: _ -> Printf.sprintf ", so `%s` is the case where only the first two are taken" (string_of_offer_case (g1 @ g2))
         | _ -> ""
       in
       raise (Except.TypeError [
         Text err; label;
         Note (Printf.sprintf "the arms of this offer are %s; a case runs when exactly the arms it names are taken%s"
           (Utils.join_and arms) both);
         Help "give each combination of arms taken its own case, or write `_ => ...` once for every combination not listed"])
     | None -> ());
    let n = List.length arm_groups in
    let tag = match join.source with
      | `SelectJoin { join_tag = Some tag; _ } -> tag
      | _ -> raise (Except.internal_error "an offer match whose arms never complete") in
    let wires, w_sel = WireCollection.add_offer_selected graph.thread_id tag n graph.wires in
    graph.wires <- wires;
    let ctx_join = BuildContext.wait graph ctx offer_td.ld.lt.live e.span in
    let mask taken =
      List.fold_left (fun (acc, bit) group ->
        ((if List.for_all (fun m -> List.mem m taken) group then acc lor bit else acc), bit lsl 1))
        (0, 1) arm_groups |> fst
    in
    (* Exact cases are patterns; a default case comes last. *)
    let exact, default = List.partition (fun (on, _) -> Option.is_some on) cases in
    let ordered = exact @ default in
    let patterns = List.map (fun (on, _) ->
      let wires, w = WireCollection.add_literal graph.thread_id ci.typedefs ci.macro_defs
        (WithLength (n, mask (Option.get on))) graph.wires in
      graph.wires <- wires;
      Typing.const_data graph (Some w) (`Array (`Logic, ParamEnv.Concrete n)) ctx_join.current) exact in
    let branch_info = {
      branch_cond_v = (Typing.immediate_data graph (Some w_sel)
        (`Array (`Logic, ParamEnv.Concrete n)) ctx_join.current).ld;
      branch_cond = (let pats = List.map (fun td -> td.ld) patterns in
        if default = [] then MatchCasesNoDefault pats else MatchCases pats);
      branch_count = List.length ordered;
      branch_fair = false;
      branch_comm = false;
      branches_to = [];
      branches_val = [];
    } in
    let branches = List.mapi (fun idx (_, body) ->
      let (br_side, ctx_b) = BuildContext.branch_side graph ctx_join branch_info idx in
      let td = construct_graphIR graph ci ctx_b body in
      (ctx_b, br_side, td)) ordered in
    branch_info.branches_to <- List.map (fun ((c : build_context), _, _) -> c.current) branches;
    branch_info.branches_val <- List.map (fun (_, _, td) -> td.ld.lt.live) branches;
    BuildContext.branch_merge ctx_join (List.map (fun (c, _, _) -> c) branches);
    let ctx_br = BuildContext.branch graph ctx_join branch_info in
    List.iter (fun (_, br_side, _) -> br_side.branch_event <- Some ctx_br.current) branches;
    let dead = List.fold_left (fun l (_, _, td) -> Utils.list_unordered_join l td.ld.lt.dead)
      offer_td.ld.lt.dead branches in
    let borrows = List.fold_left (fun l (_, _, td) -> Utils.list_unordered_join l td.ld.reg_borrows)
      offer_td.ld.reg_borrows branches in
    let lt = {live = ctx_br.current; dead} in
    match List.find_opt (fun (_, (_, _, td)) -> not (ends_in_recursion td) && Option.is_some td.ld.w)
            (List.combine ordered branches) with
    | None -> {ld = {w = None; lt; reg_borrows = borrows; dtype = unit_dtype}}
    | Some ((_, body), _) ->
      raise (Except.TypeError [
        Text "the cases of an offer match cannot give a value";
        Label (None, body.span, "this case gives a value");
        Help "store the value in a register inside the case (`set r := ...`) and read `*r` after the offer"])
  in
  let lower_offer_arm_from_root ctx_root arm_expr arm =
    match arm with
    | OfferAtom OfferWildcard -> construct_graphIR graph ci ctx_root arm_expr
    | _ ->
        let ctx_with_bindings, completion_events, recv_bindings =
          List.fold_left (fun (ctx_acc, evs, recv_bindings) atom ->
            let ctx_acc, completion_ev, recv_binding =
              lower_offer_atom_from_root ctx_root ctx_acc (instant_offer_atom atom) in
            (ctx_acc, completion_ev :: evs, (match recv_binding with Some b -> b :: recv_bindings | None -> recv_bindings))
          ) (ctx_root, [], []) (offer_atoms_of_arm arm)
        in
        let completion_event = later_events (List.rev completion_events) in
        let ctx_with_completion_bindings =
          List.fold_left (fun ctx_acc (id, ld, span) ->
            let anchored_dead = List.map (fun (_, pat) -> (completion_event, pat)) ld.lt.dead in
            let anchored_ld = {ld with lt = {live = completion_event; dead = anchored_dead}} in
            BuildContext.add_binding ctx_acc id anchored_ld span
          ) ctx_with_bindings recv_bindings
        in
        construct_graphIR graph ci {ctx_with_completion_bindings with current = completion_event} arm_expr
  in
  match e.d with
  | Literal lit ->
    let (wires', w) = WireCollection.add_literal graph.thread_id ci.typedefs ci.macro_defs lit graph.wires in
    graph.wires <- wires';
    Typing.const_data graph (Some w) (dtype_of_literal lit :> data_type) ctx.current
  | Identifier ident ->
      let ctx_val = Typing.context_lookup ctx.cg_lt_ctx ident in
      let macro_val = List.assoc_opt ident (List.map (fun (macro : macro_def) ->(macro.id, macro.value)) ci.macro_defs) in
      (match ctx_val, macro_val with
        | Some _, Some _ ->
          raise (event_graph_error_default ("Conflicting Identifier " ^ ident ^ " declarations found") e.span)
        | Some binding, None -> Typing.sync_data graph ctx.current (Typing.use_binding binding) e.span
        | None, Some value ->
          (* sized like the same integer written inline *)
          let sz = Utils.int_log2 (value + 1) in
          let (wires', w) = WireCollection.add_literal graph.thread_id
              ci.typedefs ci.macro_defs
              (WithLength (sz, value)) graph.wires in
            graph.wires <- wires';
            Typing.const_data graph (Some w) (`Array (`Logic, ParamEnv.Concrete sz)) ctx.current
        | None, None -> unknown_value graph ci ctx ident e.span
      )

  | Assign (lval, e') ->
    (* The target is resolved first only for a constructor, which needs its type. *)
    let lvi_early = match e'.d with
      | Construct _ -> Some (lvalue_info_of graph ci ctx e.span lval)
      | _ -> None in
    hint_construct (Option.map (fun l -> l.lval_dtype) lvi_early) e';
    let td = construct_graphIR graph ci ctx e' in
    let lvi = match lvi_early with Some l -> l | None -> lvalue_info_of graph ci ctx e.span lval in
    let err_string = DTypeCheck.fmt_assign lval in
    check_dtype err_string (Some lvi.lval_dtype) td.ld.dtype e.span ci.weak_typecasts ci.typedefs ci.macro_defs;
    ctx.current.actions <- (RegAssign (lvi, td.ld) |> tag_with_span e.span)::ctx.current.actions;
    let data = Typing.cycles_data graph 1 ctx.current in
    set_origin data.ld.lt.live (Printf.sprintf "assignment to `%s`" (string_of_lvalue lval)) e.span;
    data
  | Call (id, arg_list) ->
      let func = match List.find_opt (fun (f: Lang.func_def) -> f.name = id) ci.func_defs with
        | Some f -> f
        | None ->
          let funcs = List.map (fun (f : Lang.func_def) -> (f.name, "function")) ci.func_defs in
          raise (EventGraphError (Except.Text (Printf.sprintf "no function named `%s`" id)
            :: Except.codespan_local e.span :: Except.did_you_mean id funcs))
      in
      let td_args = List.map (construct_graphIR graph ci ctx) arg_list in
      let ctx' = BuildContext.clear_bindings ctx |> ref in
      if List.length td_args <> List.length func.args then (
        let n_expected = List.length func.args and n_given = List.length td_args in
        let arg_s (a : typed_arg) = match a.arg_type with
          | Some t -> a.arg_name ^ " : " ^ string_of_data_type t
          | None -> a.arg_name
        in
        raise (EventGraphError [
          Text (Printf.sprintf "`%s` takes %d %s but %d %s given" id
            n_expected (if n_expected = 1 then "argument" else "arguments")
            n_given (if n_given = 1 then "was" else "were"));
          Except.codespan_local e.span;
          Except.Note (Printf.sprintf "`%s` is declared as `func %s(%s)`" id id
            (String.concat ", " (List.map arg_s func.args)))
        ]));
        List.iter2 (fun td arg ->
        (
          let _ = td.ld.w in (* added for tc*)
          match arg.arg_type with
            | Some gtype ->
              let err_string = DTypeCheck.fmt_func_arg id arg.arg_name in
              check_dtype err_string (Some gtype) td.ld.dtype e.span ci.weak_typecasts ci.typedefs ci.macro_defs;
            | None -> ()
        );
        ctx' := BuildContext.add_binding !ctx' arg.arg_name td.ld e.span
      ) td_args func.args;
      construct_graphIR graph ci !ctx' func.body
  | Binop (binop, e1, e2) ->
    (
      let td1 = construct_graphIR graph ci ctx e1 in
      let w1 = unwrap_or_err "Invalid value" e1.span td1.ld.w in
      match e2 with
      | `List ws2 ->
        let td2_list = List.map (fun e2 ->
          let td2 = construct_graphIR graph ci ctx e2 in
          td2
        ) ws2 in
        let w2_list = List.map (fun td2 ->
          unwrap_or_err "Invalid value of second operator" e1.span td2.ld.w
        ) td2_list in
        let (wires', w) = WireCollection.add_binary graph.thread_id ci.typedefs ci.macro_defs binop w1 (`List w2_list) graph.wires in
        graph.wires <- wires';
        let new_dtype = `Array (`Logic, ParamEnv.Concrete w.size) in
        Typing.merged_data graph (Some w) new_dtype ctx.current (List.concat [[td1.ld]; List.map (fun td -> td.ld) td2_list])
      | `Single e ->
        let td2 = construct_graphIR graph ci ctx e in
        let w2 = unwrap_or_err "Invalid value of second operator" e1.span td2.ld.w in
        let (wires', w) = WireCollection.add_binary graph.thread_id ci.typedefs ci.macro_defs binop w1 (`Single w2) graph.wires in
        graph.wires <- wires';
        let err_string = DTypeCheck.fmt_binop binop in
        let label = Printf.sprintf "the left side is `%s` but the right side is `%s`"
          (string_of_data_type td1.ld.dtype) (string_of_data_type td2.ld.dtype) in
        check_dtype ~label err_string (Some td1.ld.dtype) td2.ld.dtype e.span ci.weak_typecasts ci.typedefs ci.macro_defs;
        
        let new_dtype = match binop with
        | LAnd | LOr | Lt | Gt | Lte | Gte | Eq | Neq ->
          `Logic
        | _ ->
          td1.ld.dtype
        in 
        
        Typing.merged_data graph (Some w) new_dtype ctx.current [td1.ld; td2.ld]
    )
  | Unop (unop, e') ->
    let td = construct_graphIR graph ci ctx e' in
    let w' = unwrap_or_err "Invalid value" e'.span td.ld.w in
    let (wires', w) = WireCollection.add_unary graph.thread_id ci.typedefs unop w' graph.wires in
    graph.wires <- wires';
    Typing.derived_data (Some w) td.ld
  | Tuple [] -> Typing.const_data graph None (unit_dtype) ctx.current
  | Let _ ->
    raise (Except.TypeError (GraphAnalysis.unused_let_message e.span))
  | Join (e1, e2) ->
    (
      match e1.d with
      | Let (["_"], dtype, inner_e) ->
        hint_construct dtype inner_e;
        let td1 = construct_graphIR graph ci ctx inner_e in
        let err_string = DTypeCheck.fmt_let in
        check_dtype err_string dtype td1.ld.dtype e1.span ci.weak_typecasts ci.typedefs ci.macro_defs;
        let td = construct_graphIR graph ci ctx e2 in
        let lt = Typing.lifetime_intersect graph td1.ld.lt td.ld.lt in
        {ld = {td.ld with lt}} (* forcing the bound value to be awaited *)
      | Let ([], dtype, inner_e) ->
        hint_construct dtype inner_e;
        let td1 = construct_graphIR graph ci ctx inner_e in
        let err_string = DTypeCheck.fmt_let in
        check_dtype err_string dtype td1.ld.dtype e1.span ci.weak_typecasts ci.typedefs ci.macro_defs;
        let td = construct_graphIR graph ci ctx e2 in
        let lt = Typing.lifetime_intersect graph td1.ld.lt td.ld.lt in
        {ld = {td.ld with lt}} (* forcing the bound value to be awaited *)
      | Let ([ident], dtype, inner_e) ->
          hint_construct dtype inner_e;
        let td1 = construct_graphIR graph ci ctx inner_e in
          let err_string = DTypeCheck.fmt_let_binding ident in
          check_dtype err_string dtype td1.ld.dtype e1.span ci.weak_typecasts ci.typedefs ci.macro_defs;
          let ctx' = BuildContext.add_binding ctx ident td1.ld e1.span in
          let td = construct_graphIR graph ci ctx' e2 in
          (* check if the binding is used *)
          let binding = Typing.context_lookup ctx'.cg_lt_ctx ident |> Option.get in
          (* no need to wait if the value is current *)
          if td1.ld.lt.live.id <> ctx.current.id && not binding.binding_used then (
            Except.warn [
              Text (Printf.sprintf "the value bound to `%s` may never be waited for" ident);
              Label (None, e1.span, "this value takes time to compute");
              Note "after `;` the code continues without waiting for the value, so a path that does not use it can end before the value is ready";
              Help "use `>>` instead of `;` to wait for the value, or use it on every path"
            ]
          );
          td
      | Let _ -> raise (event_graph_error_default "Discarding expression results!" e.span)
      | _ ->
        let td1 = construct_graphIR graph ci ctx e1 in
        let td = construct_graphIR graph ci ctx e2 in
        let lt = Typing.lifetime_intersect graph td1.ld.lt td.ld.lt in
        {ld = {td.ld with lt}} (* forcing the bound value to be awaited *)
    )
  | Wait (e1, e2) ->
    (
      match e1.d with
      | Let (["_"], dtype, inner_e) ->
        hint_construct dtype inner_e;
        let td1 = construct_graphIR graph ci ctx inner_e in
        let err_string = DTypeCheck.fmt_let in
        check_dtype err_string dtype td1.ld.dtype e1.span ci.weak_typecasts ci.typedefs ci.macro_defs;
        let ctx' = wait_for graph ctx td1 e1 e2 in
        construct_graphIR graph ci ctx' e2
      | Let ([], dtype, inner_e) ->
        hint_construct dtype inner_e;
        let td1 = construct_graphIR graph ci ctx inner_e in
        let err_string = DTypeCheck.fmt_let in
        check_dtype err_string dtype td1.ld.dtype e1.span ci.weak_typecasts ci.typedefs ci.macro_defs;
        let ctx' = wait_for graph ctx td1 e1 e2 in
        construct_graphIR graph ci ctx' e2
      | Let ([ident], dtype, inner_e) ->
        hint_construct dtype inner_e;
        let td1 = construct_graphIR graph ci ctx inner_e in
        let err_string = DTypeCheck.fmt_let_binding ident in
        check_dtype err_string dtype td1.ld.dtype e.span ci.weak_typecasts ci.typedefs ci.macro_defs;
        (* add the binding to the context *)
        let ctx' = wait_for graph ctx td1 e1 e2 in
        let ctx' = BuildContext.add_binding ctx' ident td1.ld e1.span in
        construct_graphIR graph ci ctx' e2
      | Let _ -> raise (event_graph_error_default "Discarding expression results!" e.span)
      | _ ->
        let td1 = construct_graphIR graph ci ctx e1 in
        let ctx' = wait_for graph ctx td1 e1 e2 in
        construct_graphIR graph ci ctx' e2
    )
  | Ready msg_spec ->
    let _ = message_of graph ci msg_spec e.span in
    (* if msg.dir <> In then (
      (* mismatching direction *)
      raise (event_graph_error_default "Mismatching message direction!" e.span)
    ); *)
    let wires, msg_valid_port = WireCollection.add_msg_valid_port graph.thread_id ci.typedefs msg_spec graph.wires in
    graph.wires <- wires;
    Typing.immediate_data graph (Some msg_valid_port) `Logic ctx.current
  | Probe msg_spec ->
    let m = message_of graph ci msg_spec e.span in
    let wires, msg_ack_port = if m.handshake_mode = Some Lang.ValidReady then (
      WireCollection.add_msg_ready_port graph.thread_id ci.typedefs msg_spec graph.wires
    )
    else WireCollection.add_msg_ack_port graph.thread_id ci.typedefs msg_spec graph.wires in
    graph.wires <- wires;
    Typing.immediate_data graph (Some msg_ack_port) `Logic ctx.current
  | Cycle n ->
    let data = Typing.cycles_data graph n ctx.current in
    set_origin data.ld.lt.live (Printf.sprintf "`cycle %d`" n) e.span;
    data
  (* Fairness only shapes the inferred type; the hardware is the same. *)
  | IfExpr (e1, e2, e3, if_fair) ->
    let td1 = construct_graphIR graph ci ctx e1 in
    (* TODO: type checking *)
    let w1 = unwrap_or_err "Invalid condition" e1.span td1.ld.w in
    let ctx' = BuildContext.wait graph ctx td1.ld.lt.live e.span in
    let branch_info = {
      branch_cond_v = td1.ld;
      branch_cond = TrueFalse;
      branch_count = 2; (* for if-else *)
      branch_fair = if_fair;
      branch_comm = SessionInfer.communicates [] e2 || SessionInfer.communicates [] e3;
      branches_to = [];
      branches_val = [];
    } in

    let (br_side_true, ctx_true) = BuildContext.branch_side graph ctx' branch_info 0 in
    let td2 = construct_graphIR graph ci ctx_true e2 in
    let (br_side_false, ctx_false) = BuildContext.branch_side graph ctx' branch_info 1 in
    let td3 = construct_graphIR graph ci ctx_false e3 in

    branch_info.branches_to <- [ctx_true.current; ctx_false.current];
    branch_info.branches_val <- [td2.ld.lt.live; td3.ld.lt.live];

    BuildContext.branch_merge ctx' [ctx_true; ctx_false];

    let ctx_br = BuildContext.branch graph ctx' branch_info in
    set_origin ctx_br.current "end of the `if`" e.span;
    br_side_true.branch_event <- Some ctx_br.current;
    br_side_false.branch_event <- Some ctx_br.current;
    let lt = {live = ctx_br.current; (* branch event is reached when either split event is reached *)
      dead = Utils.list_unordered_join td1.ld.lt.dead td2.ld.lt.dead |> Utils.list_unordered_join td3.ld.lt.dead} in
    let reg_borrows' = Utils.list_unordered_join td1.ld.reg_borrows td2.ld.reg_borrows |> Utils.list_unordered_join td3.ld.reg_borrows in
    (
      match td2.ld.w, td3.ld.w with
      | None, None -> {ld = {w = None; lt; reg_borrows = reg_borrows'; dtype = unit_dtype}}
      | Some w2, Some w3 ->
      (* TODO: check that the data types are the same *)
        let (wires', w) = WireCollection.add_switch graph.thread_id ci.typedefs [(w1, w2)] w3 graph.wires in
        graph.wires <- wires';
        {ld = {w = Some w; lt; reg_borrows = reg_borrows'; dtype = td2.ld.dtype}}
      | _ -> raise (event_graph_error_default "Invalid if expression!" e.span)
    )
  | TrySend (send_pack, e1, e2) ->
    (* try behaves as a single-branch xoffer: it asserts its own signal
       unconditionally, so either declared protocol works. *)
    HandshakeResolve.mark_protocol_agnostic e.span;
    (* data to send *)
    let msg = message_of graph ci send_pack.send_msg_spec e.span in
    check_direction graph ci send_pack.send_msg_spec msg Out e.span;
    hint_construct (Some (List.hd msg.sig_types).dtype) send_pack.send_data;
    let td_send_data = construct_graphIR graph ci ctx send_pack.send_data in
    (* Runs before handshake resolution, so use the declared annotation. *)
    let wires, w_cond =
      match CodegenPort.site_reverse_signal
              ?mode:msg.handshake_mode msg with
      | Some CodegenPort.UsesReady ->
        WireCollection.add_msg_ready_port graph.thread_id ci.typedefs send_pack.send_msg_spec graph.wires
      | _ ->
        WireCollection.add_msg_ack_port graph.thread_id ci.typedefs send_pack.send_msg_spec graph.wires
    in
    let td_cond = {
      w = Some w_cond;
      lt = {live = ctx.current; dead = [(ctx.current, `Cycles 1)]};
      reg_borrows = [];
      dtype = `Logic;
    } in
    graph.wires <- wires;
    let dtype = msg.sig_types |> List.hd |> (fun stype -> stype.dtype) in
    let err_string = DTypeCheck.fmt_send send_pack.send_msg_spec in
    check_dtype err_string (Some dtype) td_send_data.ld.dtype e.span ci.weak_typecasts ci.typedefs ci.macro_defs;

    (* TODO: dedup *)
    let branch_info = {
      branch_cond_v = td_cond;
      branch_cond = TrueFalse;
      branch_count = 2;
      branch_fair = false;
      branch_comm = false;
      branches_to = [];
      branches_val = [];
    } in

    let (br_side_true, ctx_true) = BuildContext.branch_side graph ctx branch_info 0 in
    set_origin ctx_true.current
      (msg_op_phrase "send" send_pack.send_msg_spec send_pack.send_handshake ^ " in the `try`") e.span;
    let td1 = construct_graphIR graph ci ctx_true e1 in
    let (br_side_false, ctx_false) = BuildContext.branch_side graph ctx branch_info 1 in
    let td2 = construct_graphIR graph ci ctx_false e2 in

    branch_info.branches_to <- [ctx_true.current; ctx_false.current];
    branch_info.branches_val <- [td1.ld.lt.live; td2.ld.lt.live];

    BuildContext.branch_merge ctx [ctx_true; ctx_false];

    ctx_true.current.actions <- (ImmediateSend (send_pack.send_msg_spec, td_send_data.ld, send_pack.send_handshake) |> tag_with_span e.span)::ctx_true.current.actions;

    let ctx_br = BuildContext.branch graph ctx branch_info in
    set_origin ctx_br.current "end of the `try`" e.span;
    br_side_true.branch_event <- Some ctx_br.current;
    br_side_false.branch_event <- Some ctx_br.current;
    let lt = {live = ctx_br.current; (* branch event is reached when either split event is reached *)
      dead = Utils.list_unordered_join td1.ld.lt.dead td2.ld.lt.dead |> Utils.list_unordered_join td_cond.lt.dead} in
    let reg_borrows' = Utils.list_unordered_join td1.ld.reg_borrows td2.ld.reg_borrows |> Utils.list_unordered_join td_cond.reg_borrows in
    (
      match td1.ld.w, td2.ld.w with
      | None, None -> {ld = {w = None; lt; reg_borrows = reg_borrows'; dtype = unit_dtype}}
      | Some w1, Some w2 ->
      (* TODO: check that the data types are the same *)
        let (wires', w) = WireCollection.add_switch graph.thread_id ci.typedefs [(w_cond, w1)] w2 graph.wires in
        graph.wires <- wires';
        {ld = {w = Some w; lt; reg_borrows = reg_borrows'; dtype = td2.ld.dtype}}
      | _ -> raise (event_graph_error_default "Invalid try send expression!" e.span)
    )
  | TryRecv (ident, recv_pack, e1, e2) ->
    (* try behaves as a single-branch xoffer: it asserts its own signal
       unconditionally, so either declared protocol works. *)
    HandshakeResolve.mark_protocol_agnostic e.span;
    let wires, w_cond = WireCollection.add_msg_valid_port graph.thread_id ci.typedefs recv_pack.recv_msg_spec graph.wires in
    let td_cond = {
      w = Some w_cond;
      lt = {live = ctx.current; dead = [(ctx.current, `Cycles 1)]};
      reg_borrows = [];
      dtype = `Logic; 
    } in
    graph.wires <- wires;

    (* TODO: dedup *)
    let branch_info = {
      branch_cond_v = td_cond;
      branch_cond = TrueFalse;
      branch_count = 2;
      branch_fair = false;
      branch_comm = false;
      branches_to = [];
      branches_val = [];
    } in

    let (br_side_true, ctx_true_no_binding) = BuildContext.branch_side graph ctx branch_info 0 in
    set_origin ctx_true_no_binding.current
      (msg_op_phrase "recv" recv_pack.recv_msg_spec recv_pack.recv_handshake ^ " in the `try`") e.span;

    (* message *)
    let msg = message_of graph ci recv_pack.recv_msg_spec e.span in
    let (wires', w_recv) = WireCollection.add_msg_port graph.thread_id ci.typedefs ci.macro_defs recv_pack.recv_msg_spec 0 msg graph.wires in
    graph.wires <- wires';
    let stype = List.hd msg.sig_types in
    let d_recv = delay_pat_globalise recv_pack.recv_msg_spec.endpoint stype.lifetime.e in
    let td_recv = {
      w = w_recv;
      lt = {live = ctx_true_no_binding.current; dead = [(ctx_true_no_binding.current, d_recv)]};
      reg_borrows = [];
      dtype = stype.dtype;
    } in
    let ctx_true = BuildContext.add_binding ctx_true_no_binding ident td_recv recv_pack.recv_msg_span in
    let td1 = construct_graphIR graph ci ctx_true e1 in
    let (br_side_false, ctx_false) = BuildContext.branch_side graph ctx branch_info 1 in
    let td2 = construct_graphIR graph ci ctx_false e2 in

    branch_info.branches_to <- [ctx_true.current; ctx_false.current];
    branch_info.branches_val <- [td1.ld.lt.live; td2.ld.lt.live];

    BuildContext.branch_merge ctx [ctx_true_no_binding; ctx_false];

    ctx_true.current.actions <- (ImmediateRecv (recv_pack.recv_msg_spec, recv_pack.recv_handshake) |> tag_with_span e.span)::ctx_true.current.actions;

    let ctx_br = BuildContext.branch graph ctx branch_info in
    set_origin ctx_br.current "end of the `try`" e.span;
    br_side_true.branch_event <- Some ctx_br.current;
    br_side_false.branch_event <- Some ctx_br.current;
    let lt = {live = ctx_br.current; (* branch event is reached when either split event is reached *)
      dead = Utils.list_unordered_join td1.ld.lt.dead td2.ld.lt.dead |> Utils.list_unordered_join td_cond.lt.dead} in
    let reg_borrows' = Utils.list_unordered_join td1.ld.reg_borrows td2.ld.reg_borrows |> Utils.list_unordered_join td_cond.reg_borrows in
    (
      match td1.ld.w, td2.ld.w with
      | None, None -> {ld = {w = None; lt; reg_borrows = reg_borrows'; dtype = unit_dtype}}
      | Some w1, Some w2 ->
      (* TODO: check that the data types are the same *)
        let (wires', w) = WireCollection.add_switch graph.thread_id ci.typedefs [(w_cond, w1)] w2 graph.wires in
        graph.wires <- wires';
        {ld = {w = Some w; lt; reg_borrows = reg_borrows'; dtype = td2.ld.dtype}}
      | _ -> raise (event_graph_error_default "Invalid try recv expression!" e.span)
    )

  | Match (match_v, match_arms) ->
    let td_v = construct_graphIR graph ci ctx match_v in
    let w_v = unwrap_or_err "Invalid match expression" match_v.span td_v.ld.w in
    let ctx' = BuildContext.wait graph ctx td_v.ld.lt.live e.span in
    let branch_info = {
      branch_cond_v = td_v.ld;
      branch_cond = MatchCases [];
      branch_count = List.length match_arms;
      branch_fair = false;
      branch_comm = false;
      branches_to = [];
      branches_val = [];
    } in

    let (default_arms, match_arms) =
      List.partition (fun ((pat, _) : expr_node * expr_node option) -> pat.d = Identifier "_") match_arms in
    (
      match default_arms with
      | [default_arm] ->
        let td_pats = List.map (fun (pat, _) -> construct_graphIR graph ci ctx' pat) match_arms in
        (* make sure that the patterns are all constants *)
        List.iter2
          (fun ((pat, _) : expr_node * expr_node option) td ->
            let valid =
              match td.ld.w with
              | None -> false
              | Some w -> w.is_const
            in
            if not valid then
              raise (event_graph_error_default "Match patterns must be constant values!" pat.span)
          ) match_arms td_pats;

        (* build bodies *)
        let branches = List.mapi
          (fun idx (_, body) ->
            let (br_side, ctx) = BuildContext.branch_side graph ctx' branch_info idx in
            let td = construct_graphIR graph ci ctx @@ Option.get body in
            ((ctx, br_side, td), (ctx.current, td.ld.lt.live))
          )
          match_arms
        in
        let (br_side_default, ctx_default) = BuildContext.branch_side graph ctx' branch_info (branch_info.branch_count - 1) in
        let td_default = construct_graphIR graph ci ctx_default @@ Option.get @@ snd default_arm in

        let (branches, branches_events) = List.split branches in
        let (branches_to, branches_val) = List.split branches_events in
        branch_info.branches_to <- branches_to @ [ctx_default.current];
        branch_info.branches_val <- branches_val @ [td_default.ld.lt.live];

        BuildContext.branch_merge ctx' @@ ctx_default::(List.map (fun (ctx, _, _) -> ctx) branches);
        let ctx_br = BuildContext.branch graph ctx' branch_info in
        set_origin ctx_br.current "end of the `match`" e.span;
        List.iter
          (fun (_, br_side, _) ->
            br_side.branch_event <- Some ctx_br.current
          )
          branches;
        br_side_default.branch_event <- Some ctx_br.current;
        let lt = {
          live = ctx_br.current;
          dead = List.fold_left (fun l (_, _, td) -> Utils.list_unordered_join l td.ld.lt.dead) td_v.ld.lt.dead branches;
        } in
        let reg_borrows' = List.fold_left (fun l (_, _, td) -> Utils.list_unordered_join l td.ld.reg_borrows) td_v.ld.reg_borrows branches in
        branch_info.branch_cond <- MatchCases (List.map (fun td -> td.ld) td_pats);
        if List.for_all (fun (_, _, td_val) -> Option.is_none td_val.ld.w) branches then
          {ld = {w = None; lt; reg_borrows = reg_borrows'; dtype = unit_dtype}}
        else (
          let (wires', w) = WireCollection.add_cases graph.thread_id ci.typedefs w_v
            (List.map2 (fun td_pat (_, _, td_val) -> (Option.get td_pat.ld.w, Option.get td_val.ld.w)) td_pats branches) (match td_default.ld.w with | Some w -> w | None -> raise (event_graph_error_default "Invalid match expression (exactly one default case expected)!" e.span))
            graph.wires in
          graph.wires <- wires';
          {ld = {w = Some w; lt; reg_borrows = reg_borrows'; dtype = td_default.ld.dtype}}
        )
      | _ -> raise @@ event_graph_error_default "Invalid match expression (atleast one default case expected)!" e.span
    )
  | Cast (e', dtype) ->
    hint_construct (Some dtype) e';
    let td = construct_graphIR graph ci ctx e' in
    let w = unwrap_or_err "Invalid value in cast" e'.span td.ld.w in
    let target_size = TypedefMap.data_type_size ci.typedefs ci.macro_defs dtype in
    if w.size > target_size then (
      (* Truncate: take slice of the wire to match target size *)
      let base_i = MaybeConst.Const 0 in
      let wires', w' = WireCollection.add_slice graph.thread_id w base_i target_size graph.wires in
      graph.wires <- wires';
      Typing.merged_data graph (Some w') dtype ctx.current [td.ld]
    ) else if w.size < target_size then (
      (* Extend: pad with zeros to match target size *)
      let pad_len = target_size - w.size in
      let wires', pad_w = WireCollection.add_literal graph.thread_id ci.typedefs ci.macro_defs (WithLength (pad_len, 0)) graph.wires in
      let wires', w' = WireCollection.add_concat graph.thread_id ci.typedefs ci.macro_defs [pad_w; w] wires' in
      graph.wires <- wires';
      Typing.merged_data graph (Some w') dtype ctx.current [td.ld]
    ) else (
      (* Sizes match, just update type *)
      Typing.merged_data graph (Some w) dtype ctx.current [td.ld]
    )
  | Concat es ->
    let tds = List.map (fun e' -> (e', construct_graphIR graph ci ctx e')) es in
    let ws = List.map (fun ((e', td) : expr_node * node_data) -> unwrap_or_err "Invalid value in concat" e'.span td.ld.w) tds in
    let (wires', w) = WireCollection.add_concat graph.thread_id ci.typedefs ci.macro_defs ws graph.wires in
    graph.wires <- wires';
    let new_dtype = `Array (`Logic, ParamEnv.Concrete w.size) in
    List.map (fun (_,td) -> td.ld) tds |> Typing.merged_data graph (Some w) new_dtype ctx.current
  |  Read rlval ->
    let reg_ident = Lang.get_lvalue_reg_id rlval in
    let r = match Utils.StringMap.find_opt reg_ident graph.regs with
      | Some r -> r
      | None -> not_a_register graph ci ctx ~reading:true reg_ident e.span
    in
    let (wires'', w'') = WireCollection.add_reg_read graph.thread_id ci.typedefs ci.macro_defs r graph.wires in
    graph.wires <- wires'';
    let td = {ld = {w = Some w''; lt = EventGraphOps.lifetime_const ctx.current; reg_borrows = []; dtype = r.d_type}} in
    let get_borrow_info in_off le dt w lval td' =
      match lval with 
        | Reg _ -> (dt,in_off,le,w,td')
        | Indexed (lv, idx) ->
          let inner_info = lvalue_info_of graph ci ctx e.span lv in
          let inner_le = fst inner_info.lval_range.subreg_range_interval in
          let inner_le_nd = MaybeConst.map (fun ld -> {ld}) inner_le in
          let inner_dtype = inner_info.lval_dtype in
          let (offset_le, len, dt') = TypedefMap.data_type_index ci.typedefs ci.macro_defs
            (construct_graphIR graph ci ctx)
            (binop_td_const e.span Mul)
            inner_dtype idx |> (function Some x -> x | None -> bad_index ci inner_dtype idx e.span) in
          let total_offset_le = MaybeConst.add (binop_td_const e.span Add) (_binop_td_td e.span Add) offset_le inner_le_nd in
          let off_i = MaybeConst.map_off total_offset_le in
          (* A run-time index borrows the whole register. *)
          let (off, borrow_len) = if off_i < 0 then (dynamic_index_warning reg_ident e.span; (0, le)) else (off_i, len) in
          let (wire', w') = WireCollection.add_slice graph.thread_id w (MaybeConst.map (fun td -> unwrap_or_err "Invalid indexing in lvalue" e.span td.ld.w) total_offset_le) len graph.wires in
          graph.wires <- wire';
          let new_td = match total_offset_le with
            | MaybeConst.NonConst td_offset -> Typing.merged_data graph (Some w') dt' ctx.current [td'.ld; td_offset.ld]
            | MaybeConst.Const _ -> {ld = {td'.ld with w = Some w'; dtype = dt'}}
          in
          (dt', off, borrow_len, w', new_td)
        | Indirected (lval_inner, field_id) -> 
          let lval_info_inner = lvalue_info_of graph ci ctx e.span lval_inner in
          let (inner_le, _inner_len) = lval_info_inner.lval_range.subreg_range_interval in
          let inner_le_nd = MaybeConst.map (fun ld -> {ld}) inner_le in
          let (field_offset_le, len, new_dtype) = TypedefMap.data_type_indirect ci.typedefs ci.macro_defs lval_info_inner.lval_dtype field_id
            |> (function Some x -> x | None -> bad_field ci lval_info_inner.lval_dtype field_id e.span) in
          (* total offset = inner offset + field offset *)
          let total_offset_le = MaybeConst.add_const field_offset_le (binop_td_const e.span Add) inner_le_nd in
          let off_i = MaybeConst.map_off total_offset_le in
          (* A run-time index borrows the whole register. *)
          let (off, borrow_len) = if off_i < 0 then (dynamic_index_warning reg_ident e.span; (0, le)) else (off_i, len) in
          let (wi', new_w) = WireCollection.add_slice graph.thread_id w (MaybeConst.map (fun td -> unwrap_or_err "Invalid indexing in indirection" e.span td.ld.w) total_offset_le) len graph.wires in
          graph.wires <- wi';
          let new_td = match total_offset_le with
            | MaybeConst.Const _ -> {ld = {td'.ld with w = Some new_w; dtype = new_dtype}}
            | MaybeConst.NonConst td_offset -> Typing.merged_data graph (Some new_w) new_dtype ctx.current [td'.ld; td_offset.ld]
          in
          (new_dtype, off, borrow_len, new_w, new_td)
    in
    let full_sz = TypedefMap.data_type_size ci.typedefs ci.macro_defs r.d_type in
    let (_dt,off,le,_w,td'') = get_borrow_info 0 full_sz r.d_type w'' rlval td in
    let borrow = {borrow_range = sub_reg_range reg_ident off le; borrow_start = ctx.current; borrow_source_span = e.span} in
    {ld = { td''.ld with dtype = _dt; reg_borrows = borrow :: td''.ld.reg_borrows }}
  | Debug op ->
    (
      match op with
      | DebugPrint (s, e_list) ->
        let timed_ws = List.map (construct_graphIR graph ci ctx) e_list in
        let all_w = List.for_all(
          fun td ->
            match td.ld.w with
            | Some _ -> true
            | None -> false
        ) timed_ws in 
        if not all_w then
          raise (Except.TypeError [Text "Invalid value in debug print"; Except.codespan_local e.span]);
        ctx.current.actions <- (let open EventGraph in DebugPrint (s, List.map (fun td -> td.ld) timed_ws) |> tag_with_span e.span)::ctx.current.actions;
        {ld = {w = None; lt = EventGraphOps.lifetime_const ctx.current; reg_borrows = []; dtype = unit_dtype}}
      | DebugFinish ->
        ctx.current.actions <- (let open EventGraph in tag_with_span e.span DebugFinish)::ctx.current.actions;
        {ld = {w = None; lt = EventGraphOps.lifetime_const ctx.current; reg_borrows = []; dtype = unit_dtype}}
    )
  | Send send_pack ->
    (* just check that the endpoint and the message type is defined *)
    let msg = message_of graph ci send_pack.send_msg_spec e.span in
    check_direction graph ci send_pack.send_msg_spec msg Out e.span;
    (* evaluates send pack to data *)
    let msg_dtype = (List.hd msg.sig_types).dtype in
    hint_construct (Some msg_dtype) send_pack.send_data;
    let td = construct_graphIR graph ci ctx send_pack.send_data in
    let err_string = DTypeCheck.fmt_send send_pack.send_msg_spec in
    check_dtype err_string (Some msg_dtype) td.ld.dtype e.span ci.weak_typecasts ci.typedefs ci.macro_defs;
    let ntd = Typing.send_msg_data graph send_pack.send_msg_spec send_pack.send_handshake ctx.current in
    set_origin ntd.ld.lt.live (msg_op_phrase "send" send_pack.send_msg_spec send_pack.send_handshake) e.span;
    ctx.current.sustained_actions <-
      ({
        until = ntd.ld.lt.live;
        ty = Send (send_pack.send_msg_spec, td.ld, send_pack.send_handshake)
      } |> tag_with_span e.span)::ctx.current.sustained_actions;
    ntd
| Offer _ | OfferMatch _ ->
    let offer_arms, match_cases = match e.d with
      | OfferMatch (arms, cases) -> (arms, Some cases)
      | Offer arms -> (arms, None)
      | _ -> assert false
    in
    (match match_cases, offer_else_body offer_arms with
     | Some _, Some body ->
       raise (Except.TypeError [
         Text "an `offer` with a `match` cannot have a `#` arm";
         Label (None, body.span, "this arm runs when no other arm can");
         Help "remove the `#` arm"])
     | _ -> ());
    check_offer_arm_kinds "offer" offer_arms;
    (* Blocking arms are lowered as instantaneous but fit either handshake. *)
    if offer_construct_kind offer_arms = Blocking then begin
      HandshakeResolve.mark_protocol_agnostic e.span;
      List.iter (fun (arm, _) ->
        match offer_atoms_of_arm arm with
        | [OfferRecv (_, rp)] -> HandshakeResolve.mark_offered_recv e.span rp.recv_msg_spec
        | _ -> ()) offer_arms
    end;
    let offer_arms, retry_var =
      match desugar_blocking_offer e.span offer_arms with
      | Some (arms, x) -> (arms, Some x)
      | None -> (offer_arms, None)
    in
    let offer_msg_groups =
      List.map (fun (offer_arm, _) -> offer_msg_group_of_arm offer_arm) offer_arms
    in
    let cond_td = Typing.offer_condition graph ctx offer_msg_groups (offer_construct_kind offer_arms) in
    set_origin cond_td.ld.lt.live offer_kw e.span;
    let ctx_after_choice = BuildContext.wait graph ctx cond_td.ld.lt.live e.span in
    (* The retry re-enters the choice itself, not anything before it. *)
    let ctx_after_choice = match retry_var with
      | Some x -> BuildContext.add_rec_var_binding ctx_after_choice x ctx_after_choice.current.id
      | None -> ctx_after_choice
    in
    let only_wildcard_offer =
      match offer_arms with
      | [(offer_arm, _)] -> is_wildcard_arm offer_arm
      | _ -> false
    in
    if only_wildcard_offer then (
      raise (Except.TypeError [
        Text "an `offer` needs at least one message arm";
        Label (None, keyword_span e.span "offer", "this `offer` has only an `else` branch");
        Help "add an arm such as `x = irecv ep.req => ...`, or replace the `offer` with the body of its `else` branch"])
    ) else (
      let select_context_for_arm offer_arm =
        let msg_group = offer_msg_group_of_arm offer_arm in
        let select_event = Typing.event_create graph (`Select (ctx_after_choice.current, msg_group)) in
        {
          ctx_after_choice with
          current = select_event;
          cg_lt_ctx = Typing.context_clear_used ctx_after_choice.cg_lt_ctx;
        }
      in
      let select_contexts_and_tds =
        List.map (fun (offer_arm, arm_expr) ->
          let select_ctx = select_context_for_arm offer_arm in
          let td_result = lower_offer_arm_from_root select_ctx arm_expr offer_arm in
          if ends_in_recursion td_result && not (is_wildcard_arm offer_arm) then
            raise (Except.TypeError [
              Text "an `offer` arm cannot end in `recurse`";
              Label (None, arm_expr.span, "this arm always ends in a `recurse`");
              Note "only the `else` branch of an `offer` may end in `recurse`";
              Help "let the arm finish, and put the `recurse` after the `offer`"]);
          (select_ctx, td_result)
        ) offer_arms
      in
      (* An else arm that recurses never reaches the join; it is only taken when
         no other arm is, and the join waits for the next attempt. *)
      let select_contexts_and_tds =
        List.filter (fun (_, td) -> not (ends_in_recursion td)) select_contexts_and_tds
      in
      let select_ctxs, arm_tds = List.split select_contexts_and_tds in
      let merged_event =
        match select_ctxs, arm_tds with
        | [], [] -> ctx_after_choice.current
        | _ ->
            BuildContext.branch_merge ctx_after_choice select_ctxs;
            let join_info = {
              join_parent = ctx_after_choice.current;
              join_roots = List.map (fun (select_ctx : build_context) -> select_ctx.current) select_ctxs;
              join_nodes = List.map (fun td -> td.ld.lt.live) arm_tds;
              join_tag = Option.map (fun _ -> offer_match_tag ()) match_cases;
            } in
            let join = Typing.event_create graph (`SelectJoin join_info) in
            set_origin join "end of the `offer`" e.span;
            join
      in
      let merged_dead = List.fold_left Utils.list_unordered_join
        cond_td.ld.lt.dead (List.map (fun td -> td.ld.lt.dead) arm_tds) in
      let merged_borrows = List.fold_left Utils.list_unordered_join
        [] (List.map (fun td -> td.ld.reg_borrows) arm_tds) in
      let result_w = match arm_tds with
        | [] -> None
        | hd :: _ -> hd.ld.w
      in
      let result_dtype = match arm_tds with
        | [] -> unit_dtype
        | hd :: _ -> hd.ld.dtype
      in
      let offer_td = {ld = {
        w = result_w;
        lt = {live = merged_event; dead = merged_dead};
        reg_borrows = merged_borrows;
        dtype = result_dtype;
      }} in
      match match_cases with
      | None -> offer_td
      | Some cases ->
        let arm_groups = List.map (fun (select_ctx : build_context) ->
          match select_ctx.current.source with
          | `Select (_, group) -> group
          | _ -> assert false) select_ctxs in
        lower_offer_match ctx offer_td merged_event arm_groups cases
    )
    
  | XOffer (offer_arms, state_selector, xoffer_fair) ->
    check_offer_arm_kinds "xoffer" offer_arms;
    (* A single-branch xoffer asserts its own signal unconditionally, so it
       works under either declared protocol. *)
    if List.length (List.filter (fun (arm, _) -> not (is_wildcard_arm arm)) offer_arms) = 1 then
      HandshakeResolve.mark_protocol_agnostic e.span
    else
      HandshakeResolve.mark_exclusive_offer e.span;
    let offer_arms, retry_var =
      match desugar_blocking_offer e.span offer_arms with
      | Some (arms, x) -> (arms, Some x)
      | None -> (offer_arms, None)
    in
    let offer_msg_groups =
      List.map (fun (offer_arm, _) -> offer_msg_group_of_arm offer_arm) offer_arms
    in
    let is_wildcard_present =
      List.exists (fun (offer_arm, _) -> is_wildcard_arm offer_arm) offer_arms
    in
    let offer_arm_filtered =
      List.filter (fun (offer_arm, _) -> not (is_wildcard_arm offer_arm)) offer_arms
    in
    let non_wildcard_msg_defs =
      List.map (fun (offer_arm, _) ->
        let msg_group = offer_msg_group_of_arm offer_arm in
        lookup_offer_msg_defs msg_group |> List.combine msg_group
      ) offer_arm_filtered
    in
    List.iter2 (fun (arm, _) defs ->
      List.iter2 (fun (phrase, span, _) (m, def) -> check_xoffer_handshake m def phrase span)
        (offer_arm_atoms arm) defs
    ) offer_arm_filtered non_wildcard_msg_defs;

    let cond_td = Typing.offer_condition ~fair:xoffer_fair graph ctx offer_msg_groups (offer_construct_kind offer_arms) in
    set_origin cond_td.ld.lt.live offer_kw e.span;
    let ctx = BuildContext.wait graph ctx cond_td.ld.lt.live e.span in
    (* The retry re-enters the choice itself, not anything before it. *)
    let ctx = match retry_var with
      | Some x -> BuildContext.add_rec_var_binding ctx x ctx.current.id
      | None -> ctx
    in
    
    (*==================== At this point one of the messages must have been received ==========================================================*)
    (* Now we match 1'd1 with respective valid ready port of branch conditions *)
    let length_offering = List.length offer_arms in
    (* A single-branch xoffer still needs a one-bit selector; a zero-width wire
       is not valid Verilog. Without an else arm the selector also needs a spare
       encoding meaning "no arm matched", so widen it enough to hold one. *)
    let needs_none_code =
      not (List.exists (fun (arm, _) -> is_wildcard_arm arm) offer_arms)
      && offer_construct_kind offer_arms = Instant
    in
    let bit_len =
      max 1 (Utils.int_log2 (if needs_none_code then length_offering + 1 else length_offering)) in

    let find_wire_ctx ct id =
      let keyword = keyword_span e.span (if xoffer_fair then "fair" else "xoffer") in
      let td = match Typing.context_lookup ct id with
        | Some td -> td
        | None when Utils.StringMap.mem id graph.regs ->
          raise (Except.TypeError [
            Text (Printf.sprintf "the selector of an `xoffer` must be a value, but `%s` is a register" id);
            Label (None, keyword, Printf.sprintf "this `xoffer` is selected by `%s`" id);
            Help (Printf.sprintf "read the register into a value first: `let sel = *%s >> xoffer sel { ... }`" id)])
        | None -> unknown_value graph ci ctx id keyword
      in
      let w = unwrap_or_err (Printf.sprintf "No wire associated with this binding %s" id)  e.span td.binding_val.w in
      let bit_leni = (Utils.int_log2 (List.length offer_arm_filtered)) in
      if w.size <> bit_leni then
        raise (Except.TypeError [
          Text (Printf.sprintf "the selector `%s` is %s wide but this `xoffer` needs %s" id (DTypeCheck.bits w.size) (DTypeCheck.bits bit_leni));
          Label (None, keyword, Printf.sprintf "this `xoffer` is selected by `%s`" id);
          Note (Printf.sprintf "the selector picks among %d arms, so it must be %s wide" (List.length offer_arm_filtered) (DTypeCheck.bits bit_leni));
          Help (Printf.sprintf "make `%s` %s wide, e.g. `logic[%d]`" id (DTypeCheck.bits bit_leni) bit_leni)])
      else
      (graph.wires, w)
    in

    let order = match state_selector with Some (_, order) -> order | None -> OrderRotate in
    let new_wires, sel_w = if Option.is_some state_selector then (find_wire_ctx ctx.cg_lt_ctx (fst (Option.get state_selector))) else WireCollection.add_literal graph.thread_id ci.typedefs ci.macro_defs (WithLength (bit_len, 0)) graph.wires in
    graph.wires <- new_wires;

    let wire_list = List.map readiness_wire_of_group non_wildcard_msg_defs in
    let updated_wire_list' =
      if is_wildcard_present then
        wire_list @ [negated_any_wire wire_list]
      else
        wire_list
    in

    let max_len = int_of_float (2. ** float_of_int bit_len) in
    let extended_zero_needed = max_len - length_offering in
    let updated_wire_list =
      if extended_zero_needed > 0 then
        (
        (* add 1 bit wires of zero *)
          List.fold_left (fun acc _ ->
          let (wires', zero_wire) = WireCollection.add_literal graph.thread_id ci.typedefs ci.macro_defs (WithLength (1, 0)) graph.wires in
          graph.wires <- wires';
          acc @ [zero_wire]
        ) updated_wire_list' (List.init extended_zero_needed (fun _ -> ()))
        )
      else
        updated_wire_list'
    in
    if List.length updated_wire_list < max_len then
      raise (Except.internal_error (Printf.sprintf "xoffer has %d arm wires, fewer than %d" (List.length updated_wire_list) max_len));


      let index_values = List.fold_left (fun acc idx ->
        let wc, incr_wr = WireCollection.add_literal graph.thread_id ci.typedefs ci.macro_defs (WithLength (bit_len, idx)) graph.wires in
        graph.wires <- wc;
        let wtd = Typing.immediate_data graph (Some incr_wr) `Logic ctx.current in

        acc @ [wtd]
      ) [] (List.init max_len (fun idx -> idx)) in
      let selector_indexes = List.fold_left (fun acc idx ->
        (* Step [idx] tries the arm the selector's order puts there. *)
        let step = match order with OrderRotate -> Add | OrderTree -> Xor in
        let wires, wr = WireCollection.add_binary graph.thread_id ci.typedefs ci.macro_defs step sel_w (`Single (Option.get idx.ld.w)) graph.wires in
          graph.wires <- wires;
          acc @ [wr]
      ) [] index_values in
      let wires,valid_ready_array = WireCollection.add_concat graph.thread_id ci.typedefs ci.macro_defs (List.rev updated_wire_list) graph.wires in
      graph.wires <- wires;

      let sw_cond_wires = List.fold_left (fun acc idx ->
        let (wires', sw_cond_w) = WireCollection.add_slice graph.thread_id valid_ready_array (NonConst idx) (1) graph.wires in
        graph.wires <- wires';
        acc @ [sw_cond_w]
      ) [] selector_indexes in

      let cond_value_pairs = List.combine sw_cond_wires selector_indexes in
      (* With an else arm the last arm is the unconditional fallback. Without
         one, every arm is guarded and the fallback is an index no arm uses, so
         no branch is enabled when nothing matched. *)
      let keep_n = if needs_none_code then length_offering else max_len - 1 in
      let cond_value_pairs_filtered = List.filteri (fun i _ -> i < keep_n) cond_value_pairs in
      let fallback_idx = if needs_none_code then length_offering else max_len - 1 in

      let (wires, cond_w) = WireCollection.add_switch graph.thread_id ci.typedefs cond_value_pairs_filtered (List.nth selector_indexes fallback_idx) graph.wires in
      graph.wires <- wires;

    
      let required_branch_conditions = List.filteri (fun i _ -> i < length_offering) index_values in
    let wildcard_arm =
      List.find_opt (fun (offer_arm, _) ->
        is_wildcard_arm offer_arm
      ) offer_arms
      in

    let offer_arms_new = if is_wildcard_present then offer_arm_filtered @ [Option.get wildcard_arm] else offer_arm_filtered in
    
    let branch_count = List.length offer_arms in
    let branch_info = {
      branch_cond_v = {w = Some cond_w; lt = EventGraphOps.lifetime_const ctx.current; reg_borrows = []; dtype = unit_dtype};
      (* Without an else arm an instantaneous xoffer enables no branch when no
         handshake succeeds, rather than falling through to the last one. *)
      branch_cond =
        (let cases = List.map (fun td -> td.ld) required_branch_conditions in
         if is_wildcard_present || offer_construct_kind offer_arms <> Instant then
           MatchCases cases
         else MatchCasesNoDefault cases);
      branch_count = branch_count;
      branch_fair = xoffer_fair;
      branch_comm = true;
      branches_to = [];
      branches_val = [];
    } in

    (* Process each offer arm in its own branch *)
    let branch_contexts_and_tds = List.mapi (fun idx (offer_arm, arm_expr) ->
      let (br_side, ctx_branch) = BuildContext.branch_side graph ctx branch_info idx in
      let td_result = lower_offer_arm_from_root ctx_branch arm_expr offer_arm in
      
      (br_side, ctx_branch, td_result)
    ) offer_arms_new in

    (* Collect branch information *)
    let branch_sides = List.map (fun (br_side, _, _) -> br_side) branch_contexts_and_tds in
    let branch_ctxs = List.map (fun (_, ctx_b, _) -> ctx_b) branch_contexts_and_tds in
    let branch_tds = List.map (fun (_, _, td) -> td) branch_contexts_and_tds in
    
    branch_info.branches_to <- List.map (fun (ctx_b : BuildContext.t) -> ctx_b.current) branch_ctxs;
    branch_info.branches_val <- List.map (fun td -> td.ld.lt.live) branch_tds;
    
    BuildContext.branch_merge ctx branch_ctxs;
    
    let ctx_br = BuildContext.branch graph ctx branch_info in
    set_origin ctx_br.current "end of the `xoffer`" e.span;
    List.iter (fun br_side -> br_side.branch_event <- Some ctx_br.current) branch_sides;
    
    (* Merge lifetimes and borrows from all branches *)
    let merged_dead = List.fold_left Utils.list_unordered_join [] (List.map (fun td -> td.ld.lt.dead) branch_tds) in
    let merged_borrows = List.fold_left Utils.list_unordered_join [] (List.map (fun td -> td.ld.reg_borrows) branch_tds) in
    let lt = {live = ctx_br.current; dead = merged_dead} in
    
    (* Return the selected arm's value, using the same selector as its control.
       A branch that recurses never completes, so it contributes no value. *)
    let completing =
      List.combine required_branch_conditions branch_tds
      |> List.filter (fun (_, td) -> not (ends_in_recursion td))
    in
    let branch_tds = List.map snd completing in
    let result_dtype = match branch_tds with
      | [] -> unit_dtype
      | hd::_ -> hd.ld.dtype
    in
    let result_w =
      if List.for_all (fun td -> Option.is_none td.ld.w) branch_tds then None
      else (
        let values = List.map (fun td ->
          let label = Printf.sprintf "one branch gives `%s` but another gives `%s`"
            (string_of_data_type result_dtype) (string_of_data_type td.ld.dtype) in
          check_dtype ~label "in the results of the `xoffer` branches"
            (Some result_dtype) td.ld.dtype e.span
            ci.weak_typecasts ci.typedefs ci.macro_defs;
          unwrap_or_err "Every value-returning xoffer branch must return a value" e.span td.ld.w
        ) branch_tds in
        let cases = List.map2 (fun (index, _) value -> (Option.get index.ld.w, value))
          completing values in
        let wires, result = WireCollection.add_cases graph.thread_id ci.typedefs
          cond_w cases (List.hd values) graph.wires in
        graph.wires <- wires;
        Some result
      )
    in
    
   {ld = {w = result_w; lt; reg_borrows = merged_borrows; dtype = result_dtype}}



    
  | Recv recv_pack ->
    let msg = message_of graph ci recv_pack.recv_msg_spec e.span in
    check_direction graph ci recv_pack.recv_msg_spec msg Inp e.span;
    let (wires', w) = WireCollection.add_msg_port graph.thread_id ci.typedefs ci.macro_defs recv_pack.recv_msg_spec 0 msg graph.wires in
    graph.wires <- wires';
    let ntd = Typing.recv_msg_data graph w recv_pack.recv_msg_spec msg recv_pack.recv_handshake ctx.current in
    set_origin ntd.ld.lt.live (msg_op_phrase "recv" recv_pack.recv_msg_spec recv_pack.recv_handshake) e.span;
    ctx.current.sustained_actions <-
      ({until = ntd.ld.lt.live; ty = Recv (recv_pack.recv_msg_spec, recv_pack.recv_handshake)} |> tag_with_span e.span)::ctx.current.sustained_actions;
    ntd
  | Indirect (e', fieldname) ->
    let td = construct_graphIR graph ci ctx e' in
    let w = unwrap_or_err "Invalid value in indirection" e'.span td.ld.w in
    let (offset_le, len, new_dtype) = TypedefMap.data_type_indirect ci.typedefs ci.macro_defs td.ld.dtype fieldname
      |> (function Some x -> x | None -> bad_field ci td.ld.dtype fieldname e.span) in
    let (wires', new_w) = WireCollection.add_slice graph.thread_id w (Const offset_le) len graph.wires in
    graph.wires <- wires';
    {ld = {
      td.ld with
      w = Some new_w;
      dtype = new_dtype
    }
    }
  | Index (e', ind) ->
    let td = construct_graphIR graph ci ctx e' in
    let w = unwrap_or_err "Invalid value in indexing" e'.span td.ld.w in
    let (offset_le, len, new_dtype) =
      TypedefMap.data_type_index ci.typedefs ci.macro_defs
        (construct_graphIR graph ci ctx)
        (binop_td_const e.span Mul)
        td.ld.dtype ind
      |> (function Some x -> x | None -> bad_index ci td.ld.dtype ind e.span) in
    let wire_of (td:node_data) = unwrap_or_err (Printf.sprintf "Invalid indexing for %s in data type %s" (string_of_index ind) (Lang.string_of_data_type td.ld.dtype)) e.span td.ld.w in
    let offset_le_w = MaybeConst.map wire_of offset_le in
    let (wires', new_w) = WireCollection.add_slice graph.thread_id w offset_le_w len graph.wires in
    graph.wires <- wires';
    (
      match offset_le with
      | Const _ -> {ld = {td.ld with w = Some new_w; dtype = new_dtype}}
      | NonConst td_offset ->
          Typing.merged_data graph (Some new_w) new_dtype ctx.current [td.ld; td_offset.ld]
    )
  | Record (record_ty_name, field_exprs, None) ->
    (
      match TypedefMap.find_opt record_ty_name ci.typedefs with
      | Some ({body = `Record raw_fields; _} as tdef) ->
        (
          match Utils.list_match_reorder (List.map (fun f -> fst f.d) raw_fields) field_exprs with
          | Some expr_reordered ->
            let built = List.map2 (fun f e' ->
              if tdef.params = [] then hint_construct (Some (snd f.d)) e';
              (e', construct_graphIR graph ci ctx e')) raw_fields expr_reordered in
            let params = if tdef.params = [] then [] else
              infer_record_params ci tdef (List.map2 (fun f (_, td) -> (fst f.d, td.ld.dtype)) raw_fields built) e.span in
            let record_fields = match TypedefMap.data_type_name_resolve ci.typedefs (`Named (record_ty_name, params)) with
              | Some (`Record fs) -> fs
              | _ -> raise (event_graph_error_default "Invalid record type name!" e.span) in
            let tds = List.map2 (fun {d = (field_name, expected_dtype); _} ((e', td) : expr_node * node_data) ->
              let err_string = DTypeCheck.fmt_record_field field_name in
              check_dtype err_string (Some expected_dtype) td.ld.dtype e'.span ci.weak_typecasts ci.typedefs ci.macro_defs;
              (e', td)
            ) record_fields built in
            let ws = List.rev_map (fun ((e', td) : expr_node * node_data) ->
              unwrap_or_err "Invalid value in record field" e'.span td.ld.w) tds in
            let (wires', w) = WireCollection.add_concat graph.thread_id ci.typedefs ci.macro_defs ws graph.wires in
            graph.wires <- wires';
            List.map (fun (_, td) -> td.ld) tds |> Typing.merged_data graph (Some w) (`Named (record_ty_name, params)) ctx.current
          | _ -> raise (event_graph_error_default "Invalid record type value!" e.span)
        )
      | _ -> raise (event_graph_error_default "Invalid record type name!" e.span)
    )
  | Record (record_ty_name, field_exprs, Some field_base) ->
      (* record update *)
      let td_base = construct_graphIR graph ci ctx field_base in
      let record_ty = match td_base.ld.dtype with
        | `Named (n, ps) when n = record_ty_name -> `Named (n, ps)
        | _ -> `Named (record_ty_name, []) in
      let tds = List.map (fun (field_ident, e') -> (field_ident, e', construct_graphIR graph ci ctx e')) field_exprs in
      let updates =
        (* bruteforce *)
        List.map (fun (field_ident, _e', td) ->
          match TypedefMap.data_type_indirect ci.typedefs ci.macro_defs record_ty field_ident with
          | None -> 
            let err_string = Printf.sprintf "In record update: Invalid field %s for record type %s" field_ident record_ty_name in
             raise (event_graph_error_default err_string e.span)
          | Some (offset_le, len, _dtype) -> (offset_le, len, Option.get td.ld.w)
        ) tds in
      let (wires', w) = WireCollection.add_update graph.thread_id ci.typedefs (Option.get td_base.ld.w) updates graph.wires in
      graph.wires <- wires';
      Typing.merged_data graph (Some w) record_ty ctx.current (td_base.ld::(List.map (fun (_, _, td) -> td.ld) tds))
  | Construct (cstr_spec, cstr_expr_opt) ->
    let hint = !construct_hint in
    construct_hint := None;
    let ty_name = cstr_spec.variant_ty_name in
    let ctor = ty_name ^ "::" ^ cstr_spec.variant in
    let tdef = match TypedefMap.find_opt ty_name ci.typedefs with
      | Some ({body = `Variant _; _} as tdef) -> tdef
      | _ -> raise (event_graph_error_default (Printf.sprintf "`%s` is not an enum type" ty_name) e.span) in
    let raw_variants = match tdef.body with `Variant (_, vs) -> vs | _ -> [] in
    let raw_variant = match List.find_opt (fun {d = (x, _, _); _} -> x = cstr_spec.variant) raw_variants with
      | Some v -> v
      | None ->
        let names = List.map (fun {d = (x, _, _); _} -> (x, "variant")) raw_variants in
        raise (EventGraphError (Except.Text (Printf.sprintf "enum `%s` has no variant `%s`" ty_name cstr_spec.variant)
          :: Except.codespan_local e.span :: Except.did_you_mean cstr_spec.variant names)) in
    let (_, raw_dtype_opt, _) = raw_variant.d in
    (match raw_dtype_opt, cstr_expr_opt with
     | Some dt, None ->
       raise (EventGraphError [
         Text (Printf.sprintf "`%s` carries a value of type `%s`, but none was given" ctor (string_of_data_type dt));
         Except.codespan_local e.span;
         Help (Printf.sprintf "write `%s(value)`" ctor)])
     | None, Some arg ->
       raise (EventGraphError [
         Text (Printf.sprintf "`%s` carries no value, but one was given" ctor);
         Except.codespan_local arg.span;
         Help (Printf.sprintf "write `%s`" ctor)])
     | _ -> ());
    (* Parameters come from the expected type, or else from the carried value. *)
    let (params, early_td) =
      if tdef.params = [] then ([], None) else
      match hint with
      | Some (`Named (n, ps)) when n = ty_name && List.length ps = List.length tdef.params -> (ps, None)
      | _ ->
        match raw_dtype_opt, cstr_expr_opt with
        | Some decl, Some arg ->
          let td = construct_graphIR graph ci ctx arg in
          (infer_params ci tdef [(decl, td.ld.dtype)] ~what:"the carried value does not determine it" e.span, Some td)
        | _ -> (infer_params ci tdef [] ~what:"no value or expected type determines it" e.span, None)
    in
    let enum_ty = `Named (ty_name, params) in
    let variant_val = match TypedefMap.data_type_name_resolve ci.typedefs enum_ty with
      | Some (`Variant _ as v) -> v
      | _ -> raise (event_graph_error_default "Invalid variant type name!" e.span) in
    let e_dtype_opt = variant_lookup_dtype variant_val cstr_spec.variant in
    let tag_size = variant_tag_size variant_val
    and tot_size = TypedefMap.data_type_size ci.typedefs ci.macro_defs variant_val
    and var_idx = variant_lookup_index variant_val cstr_spec.variant
      |> unwrap_or_err ("Invalid constructor: " ^ cstr_spec.variant) e.span in
    let add_tag () = WireCollection.add_literal graph.thread_id ci.typedefs ci.macro_defs
      (WithLength (tag_size, var_idx)) graph.wires in
    (
      match e_dtype_opt, cstr_expr_opt with
      | Some e_dtype, Some cstr_expr ->
        let td = match early_td with
          | Some td -> td
          | None -> (hint_construct (Some e_dtype) cstr_expr; construct_graphIR graph ci ctx cstr_expr) in
        let (wires', w_tag) = add_tag () in
        check_dtype (DTypeCheck.fmt_variant ty_name cstr_spec.variant) (Some e_dtype) td.ld.dtype cstr_expr.span ci.weak_typecasts ci.typedefs ci.macro_defs;
        let w = unwrap_or_err "Invalid value in variant construction" cstr_expr.span td.ld.w in
        let data_size = TypedefMap.data_type_size ci.typedefs ci.macro_defs e_dtype in
        let (wires', new_w) = if tot_size = tag_size + data_size then
          WireCollection.add_concat graph.thread_id ci.typedefs ci.macro_defs [w; w_tag] wires'
        else begin
          let (wires', w_pad) = WireCollection.add_literal graph.thread_id ci.typedefs ci.macro_defs
            (WithLength (tot_size - tag_size - data_size, 0)) wires' in
          WireCollection.add_concat graph.thread_id ci.typedefs ci.macro_defs [w_pad; w; w_tag] wires'
        end in
        graph.wires <- wires';
        {ld = { td.ld with w = Some new_w; dtype = enum_ty }}
      | _ ->
        let (wires', w_tag) = add_tag () in
        let (wires', new_w) = if tot_size = tag_size then
          (wires', w_tag)
        else begin
          let (wires', w_pad) = WireCollection.add_literal graph.thread_id ci.typedefs ci.macro_defs
            (WithLength (tot_size - tag_size, 0)) wires' in
          WireCollection.add_concat graph.thread_id ci.typedefs ci.macro_defs [w_pad; w_tag] wires'
        end in
        graph.wires <- wires';
        Typing.const_data graph (Some new_w) enum_ty ctx.current
    )
  | List li ->
    let tds = List.map (construct_graphIR graph ci ctx) li in
    let ws = List.map (fun td -> unwrap_or_err "Invalid wires!" e.span td.ld.w) tds in
    let (wires', new_w) = WireCollection.add_list graph.thread_id ci.typedefs ws graph.wires
      |> unwrap_or_err "Invalid list!" e.span in
    graph.wires <- wires';
    let td = List.hd tds in
    Typing.merged_data graph (Some new_w) (`Array (td.ld.dtype, ParamEnv.Concrete (List.length tds))) ctx.current (List.map (fun td -> td.ld) tds)
  | Recurse ->
    ctx.current.is_loop_terminal <- true;
    ctx.current.is_recurse <- true;
    Typing.const_data graph None unit_dtype ctx.current
  | Recursion (id, body) ->
    (* For checking, unroll once so uses in adjacent iterations are compared,
       as is done for thread-level recursion. *)
    let body =
      if ctx.lt_check_phase then GraphAnalysis.unfold_named_recursion id body else body
    in
    (* Recursion re-enters a fresh entry step in the same cycle, so actions
       already on the current event are not run again. *)
    let entry = Typing.event_create graph (`Seq (ctx.current, `Cycles 0)) in
    let ctx = {ctx with current = entry} in
    let new_ctx = BuildContext.add_rec_var_binding ctx id ctx.current.id in
    construct_graphIR graph ci new_ctx body
  | Recursor id ->
    let rec_event_id = match BuildContext.lookup_rec_var_binding ctx id with
      | Some n -> n
      | None ->
        let enclosing = List.map (fun (name, _) -> (name, "`rec` block")) ctx.rec_var_map in
        raise (Except.TypeError (
          Except.[Text (Printf.sprintf "`recurse %s` is outside any `rec %s` block" id id);
           Label (None, e.span, Printf.sprintf "there is no enclosing `rec %s { ... }`" id);
           Note (Printf.sprintf "`recurse %s` starts the enclosing `rec %s { ... }` block again, so it must be written inside it" id id)]
          @ Except.did_you_mean id enclosing))
    in
    (* The check graph is already unrolled, so the last copy ends here instead
       of looping back; this keeps the graph acyclic. *)
    if ctx.lt_check_phase then begin
      check_recursion_delay graph id rec_event_id ctx.current e.span;
      ctx.current.is_recurse <- true;
      Typing.const_data graph None unit_dtype ctx.current
    end else
    let rec_event = Typing.lookup_event graph rec_event_id
      |> unwrap_or_err ("Invalid recursion event id " ^ string_of_int rec_event_id) e.span in
    ctx.current.is_recurse <- true;
    Typing.create_recurse_td rec_event ctx.current.id

  | Tuple comps ->
    (* Components are concatenated with the first one in the most significant bits. *)
    let tds = List.map (construct_graphIR graph ci ctx) comps in
    let ws = List.map2 (fun (c : expr_node) td -> unwrap_or_err "Invalid value in tuple" c.span td.ld.w) comps tds in
    let (wires', w) = WireCollection.add_concat graph.thread_id ci.typedefs ci.macro_defs ws graph.wires in
    graph.wires <- wires';
    Typing.merged_data graph (Some w) (`Tuple (List.map (fun td -> td.ld.dtype) tds)) ctx.current (List.map (fun td -> td.ld) tds)
