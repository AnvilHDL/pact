open Lang
open Except

let lookup_interface (interfaces : session_def ast_node list) (intf : identifier) : session_def ast_node option =
    List.find_opt (fun (s:session_def ast_node) -> s.d.name = intf) interfaces

(** The interface named [intf], used at [span]. *)
let find_interface (interfaces : session_def ast_node list) (intf : identifier) span =
  match lookup_interface interfaces intf with
  | Some s -> s
  | None ->
    let names = List.map (fun (sd : session_def ast_node) -> (sd.d.name, "interface")) interfaces in
    raise (Except.TypeError (
      [Text (Printf.sprintf "no interface named `%s`" intf); Except.codespan_local span]
      @ Except.did_you_mean intf names))


let rec highest_level_endpoint (session_type : session_type) : identifier list =
    
    match session_type with
    | StyAtom (AtomicAct (AtomNBMsg m)) -> [m.endpoint]
    | StyAtom (AtomicAct (AtomBMsg m)) -> [m.endpoint]
    | StyAtom (AtomDelay _) -> []
    | StySeq (s1, s2) | StyParallel (s1, s2) | StyChoice (s1, s2) | StyFairChoice (s1, s2) -> (match highest_level_endpoint s1 with
        | [] -> highest_level_endpoint s2
        | eps1 -> eps1 @ highest_level_endpoint s2
    )
    | StyOffer ps | StyXOffer ps | StyFairXOffer ps ->
        (
        let endpoints = List.flatten (List.map (fun oty ->
            match oty.trigger with
            | AtomicAct (AtomNBMsg m) -> [m.endpoint]
            | AtomicAct (AtomBMsg m) -> [m.endpoint]
            | AtomDelay _ -> []
            | _ -> raise (Except.TypeError [Text ("Unsupported atomic action in highest level endpoint extraction"^(string_of_atomic_action_with_gap oty.trigger))])
        ) ps) in
        let endpoints_continuation = List.flatten (List.map (fun oty ->
            match oty.continuation with
            | Some cont -> highest_level_endpoint cont
            | None -> []
        ) ps) in
        endpoints @ endpoints_continuation
        )

    | StyFuture s -> highest_level_endpoint s
    | StySkip -> []
    | StyRec (_, ty) -> highest_level_endpoint ty
    | StyVar _ -> []
    | StyLet (_, s1, s2) -> highest_level_endpoint s1 @ highest_level_endpoint s2
    | _ -> []
    

(* Error for a pool type that is not defined. *)
let no_pool_error name (p_defs : interface_pool_def ast_node list) span =
  let pools = List.map (fun (pd : interface_pool_def ast_node) -> (pd.d.pool_id, "pool")) p_defs in
  raise (Except.TypeError (
    [Text (Printf.sprintf "no pool named `%s`" name); Except.codespan_local span]
    @ Except.did_you_mean name pools))

(* Error for [p.m] where pool instance [p] has no member [m]. *)
let no_member_error (ip : ifc_instantiation) (pool_def : interface_pool_def ast_node) span =
  let members = List.map (fun (m : interface_mem_def ast_node) -> (m.d.inf_mem_id, "member"))
    pool_def.d.interface_members in
  raise (Except.TypeError (
    [Text (Printf.sprintf "pool instance `%s` has no member named `%s`" ip.pid ip.pifc_id);
     Except.codespan_local span;
     Note (Printf.sprintf "`%s` is a `%s` pool" ip.pid pool_def.d.pool_id)]
    @ Except.did_you_mean ip.pifc_id members))

let lookup_pool_inst_from_pools (id : identifier) (p_defs : (interface_pool_def ast_node) list) (default_span : code_span) =
  match List.find_opt (fun (pd : interface_pool_def ast_node) -> pd.d.pool_id = id) p_defs with
  | Some pool_def -> pool_def
  | None -> no_pool_error id p_defs default_span

let lookup_channel_inst_from_pools (p : pool_inst) (p_defs : (interface_pool_def ast_node) list) (default_span : code_span) =
  (lookup_pool_inst_from_pools p.p_ty p_defs default_span).d.pool_channels

let lookup_pool_ty_from_id (id : identifier) (p_defs : (pool_inst ast_node) list) (default_span : code_span) =
  match List.find_opt (fun (pi : pool_inst ast_node) -> pi.d.p_id = id) p_defs with
  | Some pool_inst -> pool_inst.d.p_ty
  | None ->
    let insts = List.map (fun (pi : pool_inst ast_node) -> (pi.d.p_id, "pool instance")) p_defs in
    raise (Except.TypeError (
      [Text (Printf.sprintf "no pool instance named `%s`" id);
       Except.codespan_local default_span;
       Note "a process creates a pool instance with `pool p : <pool name>;`"]
      @ Except.did_you_mean id insts))

(* The endpoints that [spawn proc[p.m]] passes to the process. *)
let get_params_from_interface_params (ip : ifc_instantiation) (p_defs : (interface_pool_def ast_node) list) (ifc_list : (pool_inst ast_node) list) (default_span : code_span) =
  let pi = lookup_pool_ty_from_id ip.pid ifc_list default_span in
  let pool_def = lookup_pool_inst_from_pools pi p_defs default_span in
  match List.find_opt (fun p -> p.d.inf_mem_id = ip.pifc_id) pool_def.d.interface_members with
  | Some interface_member ->
    (match interface_member.d.interface_class_id, interface_member.d.member_proc with
     | Some intf_id, _ | None, Some intf_id ->
       List.map (fun param -> Lang.SingleEp param) intf_id.params
     | None, None ->
       raise (Except.TypeError [
         Text (Printf.sprintf "pool member `%s` names no endpoints to spawn a process on" ip.pifc_id);
         Except.codespan_local default_span;
         Note (Printf.sprintf "`%s` is given a session type directly; a member written `%s : intfc(a, b)` or `%s : proc p(a, b)` names its endpoints"
           ip.pifc_id ip.pifc_id ip.pifc_id);
         Help (Printf.sprintf "declare an interface with this session type and write `%s : <interface>(<endpoints>)` in the pool" ip.pifc_id)])
    )
  | None -> no_member_error ip pool_def default_span


(* === Quantifier Expansion Functions === *)

(* Substitute a quantified variable with a concrete integer value in a session type *)
(* This function respects nested quantifier scopes - inner variables shadow outer ones *)

let subsitute_action (action : atomic_action_with_gap) var_name value  =
    (
     match action with
     | AtomicAct (AtomNBMsg msg_spec) ->
          let new_endpoint = Lang.sub_ep_index msg_spec value var_name in
          AtomicAct (AtomNBMsg new_endpoint)
     | AtomicAct (AtomBMsg msg_spec) ->
          let new_endpoint = Lang.sub_ep_index msg_spec value var_name in
          AtomicAct (AtomBMsg new_endpoint)
     | _ ->  action
     )


let rec substitute_quantified_var (var_name : identifier) (value : int) (sty : session_type) : session_type =
  match sty with
  | StySeq (s1, s2) -> 
      StySeq (substitute_quantified_var var_name value s1, 
              substitute_quantified_var var_name value s2)
  | StyChoice (s1, s2) -> 
      StyChoice (substitute_quantified_var var_name value s1, 
                 substitute_quantified_var var_name value s2)
  | StyFairChoice (s1, s2) ->
      StyFairChoice (substitute_quantified_var var_name value s1,
                     substitute_quantified_var var_name value s2)
  | StyParallel (s1, s2) -> 
      StyParallel (substitute_quantified_var var_name value s1, 
                   substitute_quantified_var var_name value s2)
  | StyFuture s -> 
      StyFuture (substitute_quantified_var var_name value s)
  | StyAtom action -> 
    StyAtom (subsitute_action action var_name value)
  | StyXOffer offerings ->
      let subst_offering (off : offering_session_type) : offering_session_type =
        {
          trigger = subsitute_action off.trigger var_name value;
          continuation = Option.map (substitute_quantified_var var_name value) off.continuation;
        }
      in
      StyXOffer (List.map subst_offering offerings)
  | StyFairXOffer offerings ->
      (match substitute_quantified_var var_name value (StyXOffer offerings) with
       | StyXOffer offerings -> StyFairXOffer offerings
       | other -> other)
  | StyOffer offerings ->
      let subst_offering (off : offering_session_type) : offering_session_type =
        {
          trigger = subsitute_action off.trigger var_name value;
          continuation = Option.map (substitute_quantified_var var_name value) off.continuation;
        }
      in
      StyOffer (List.map subst_offering offerings)
  | StyOfferMatch (offerings, cases) ->
      let subst_offering (off : offering_session_type) : offering_session_type =
        {
          trigger = subsitute_action off.trigger var_name value;
          continuation = Option.map (substitute_quantified_var var_name value) off.continuation;
        }
      in
      let subst_case (c : offer_match_case) = {
        match_on = Option.map (List.map (fun m -> Lang.sub_ep_index m value var_name)) c.match_on;
        match_body = substitute_quantified_var var_name value c.match_body;
      } in
      StyOfferMatch (List.map subst_offering offerings, List.map subst_case cases)
  | StySkip -> StySkip
  | StyEnd id -> StyEnd id
  | StyRec (id, s) -> 
      StyRec (id, substitute_quantified_var var_name value s)
  | StyVar id -> 
      StyVar id
  | StyLet (id, s1, s2) -> 
      StyLet (id, 
              substitute_quantified_var var_name value s1, 
              substitute_quantified_var var_name value s2)
  | StyForall (op, id, qty, body, ex) ->
      if id = var_name then
        StyForall (op, id, qty, body, ex)  (* Inner shadows outer - no substitution *)
      else
        StyForall (op, id, qty, substitute_quantified_var var_name value body, ex)


(* Generate list of values from quantifier range, excluding specified members *)
let generate_quantifier_values (qty : quant_type) (exclusions : quant_member option) : int list =
  match qty with
  | QuantRange (start, end_val) ->
      let all_values = List.init (end_val - start + 1) (fun i -> start + i) in
      match exclusions with
      | None -> all_values
      | Some (QuantSingleInt excluded) ->
          List.filter (fun v -> v <> excluded) all_values
      | Some (QuantIntList excluded_list) ->
          let excluded_set = List.fold_left (fun set v -> Utils.IntSet.add v set) 
                                           Utils.IntSet.empty excluded_list in
          List.filter (fun v -> not (Utils.IntSet.mem v excluded_set)) all_values



let has_substring (s : string) (sub : string) : bool =
  let rec aux i j =
    if j = String.length sub then true
    else if i = String.length s then false
    else if String.get s i = String.get sub j then aux (i + 1) (j + 1)
    else aux (i + 1) 0
  in
  aux 0 0
let is_quantified_action (action : atomic_action_with_gap) (var_name : identifier) : bool =
  let var_string = "["^var_name^"]" in
  match action with
  | AtomicAct (AtomNBMsg msg_spec) ->
      has_substring msg_spec.endpoint var_string
  | AtomicAct (AtomBMsg msg_spec) ->
      has_substring msg_spec.endpoint var_string
  | _ -> false

let is_quantified (sty : session_type option) (var_name : identifier) : bool =
  match sty with
  | None -> false
  | Some sty ->
    let string_of_sty = string_of_protocol in
    let string_of_var = "["^var_name^"]" in
    has_substring (string_of_sty sty) string_of_var

(* Expand a single quantifier, combining instances based on operator *)
let expand_single_quantifier 
    (op : quant_operator) 
    (var_name : identifier) 
    (qty : quant_type) 
    (body : session_type) 
    (exclusions : quant_member option) : session_type =
  
  let () = match qty with
    | QuantRange (start, end_val) ->
        if start > end_val then
          raise (Except.TypeError [Text (Printf.sprintf 
            "Invalid quantifier range [%d..%d]: start must be <= end" start end_val)])
  in
  
  let values = generate_quantifier_values qty exclusions in
  
  if values = [] then
    StySkip
  else
    let quantified = is_quantified (Some body) var_name in
    let out_op = match op with
      | QuantSum -> true
      | QuantProduct -> true
      | _ -> false
    in
    let instances = if quantified&&out_op then List.map (fun v -> substitute_quantified_var var_name v body) values else [body] in
    

    match op with
    | QuantSum ->
        let rec unfold_sum lst =
          match lst with
          | [] -> StySkip
          | [x] -> x
          | x::xs -> StyChoice (x, unfold_sum xs)
        in
        unfold_sum instances
    
    | QuantProduct ->
        let rec unfold_prod lst =
          match lst with
          | [] -> StySkip
          | [x] -> x
          | x::xs -> StyParallel (x, unfold_prod xs)
        in
        unfold_prod instances
    
    | QuantOffer ->
    (
      match body with
      | StyOffer offer_arms ->
          let quantified_arms = List.filter (fun arm ->
              (is_quantified arm.continuation var_name) || (is_quantified_action arm.trigger var_name)
          ) offer_arms in
          let err_msg = ([Text (Printf.sprintf "Quantifier expansion error %s in %s : No quantified arms found in offer session type body" var_name (string_of_protocol body))]) in
          assert_with_info ((List.length quantified_arms) > 0) err_msg;
          let unquantified_arms = List.filter (fun arm ->
            not ((is_quantified arm.continuation var_name) || (is_quantified_action arm.trigger var_name))
          ) offer_arms in
          let err_msg = ([Text "Quantifier expansion error %s : Somehow unquantified arms and quantified arms do not add up to total arms"]) in
          assert_with_info (((List.length unquantified_arms) + (List.length quantified_arms)) = (List.length offer_arms)) err_msg;
          let quantified_expanded_arms = List.map( fun arm -> 
            let expanded_arms = List.fold_left (fun acc v ->
              let substituted_arm = {
                trigger = subsitute_action arm.trigger var_name v;
                continuation = Option.map (fun cont -> substitute_quantified_var var_name v cont) arm.continuation;
              } in
              acc @ [substituted_arm]
            ) [] values in
            expanded_arms
          ) quantified_arms in
          let flattened_quantified_arms = List.flatten quantified_expanded_arms in
          StyOffer (unquantified_arms @ flattened_quantified_arms)
      | _ -> raise (Except.TypeError [Text 
          "Quantifier with offer operator (⊗) must have an offer session type as body"])
    )
    
    | QuantXOffer ->

    (
          match body with
          | StyXOffer offer_arms ->
              let quantified_arms = List.filter (fun arm ->
                  (is_quantified arm.continuation var_name) || (is_quantified_action arm.trigger var_name)
              ) offer_arms in
              let err_msg = ([Text (Printf.sprintf "Quantifier expansion error %s in %s : No quantified arms found in offer session type body" var_name (string_of_protocol body))]) in
              assert_with_info ((List.length quantified_arms) > 0) err_msg;
              let unquantified_arms = List.filter (fun arm ->
                not ((is_quantified arm.continuation var_name) || (is_quantified_action arm.trigger var_name))
              ) offer_arms in
              let err_msg = ([Text "Quantifier expansion error %s : Somehow unquantified arms and quantified arms do not add up to total arms"]) in
              assert_with_info (((List.length unquantified_arms) + (List.length quantified_arms)) = (List.length offer_arms)) err_msg;
              let quantified_expanded_arms = List.map( fun arm -> 
                let expanded_arms = List.fold_left (fun acc v ->
                  let substituted_arm = {
                    trigger = subsitute_action arm.trigger var_name v;
                    continuation = Option.map (fun cont -> substitute_quantified_var var_name v cont) arm.continuation;
                  } in
                  acc @ [substituted_arm]
                ) [] values in
                expanded_arms
              ) quantified_arms in
              let flattened_quantified_arms = List.flatten quantified_expanded_arms in
              StyXOffer (unquantified_arms @ flattened_quantified_arms)
          | _ -> raise (Except.TypeError [Text 
              "Quantifier with offer operator (⊗) must have an offer session type as body"])
      )
      
      


(* Recursively expand all quantifiers in a session type *)
let rec expand_quantifiers (sty : session_type) : session_type =
  match sty with
  | StySeq (s1, s2) -> 
      StySeq (expand_quantifiers s1, expand_quantifiers s2)
  | StyChoice (s1, s2) -> 
      StyChoice (expand_quantifiers s1, expand_quantifiers s2)
  | StyFairChoice (s1, s2) ->
      StyFairChoice (expand_quantifiers s1, expand_quantifiers s2)
  | StyParallel (s1, s2) -> 
      StyParallel (expand_quantifiers s1, expand_quantifiers s2)
  | StyFuture s -> 
      StyFuture (expand_quantifiers s)
  | StyAtom _ -> 
      sty
  | StyXOffer offerings ->
      let expand_offering (off : offering_session_type) : offering_session_type =
        {
          trigger = off.trigger;
          continuation = Option.map expand_quantifiers off.continuation;
        }
      in
      StyXOffer (List.map expand_offering offerings)
  | StyFairXOffer offerings ->
      (match expand_quantifiers (StyXOffer offerings) with
       | StyXOffer offerings -> StyFairXOffer offerings
       | other -> other)
  | StyOffer offerings ->
      let expand_offering (off : offering_session_type) : offering_session_type =
        {
          trigger = off.trigger;
          continuation = Option.map expand_quantifiers off.continuation;
        }
      in
      StyOffer (List.map expand_offering offerings)
  | StyOfferMatch (offerings, cases) ->
      let expand_offering (off : offering_session_type) : offering_session_type =
        { off with continuation = Option.map expand_quantifiers off.continuation }
      in
      StyOfferMatch (List.map expand_offering offerings,
        List.map (fun c -> { c with match_body = expand_quantifiers c.match_body }) cases)
  | StySkip -> StySkip
  | StyEnd id -> StyEnd id
  | StyRec (id, s) -> 
      StyRec (id, expand_quantifiers s)
  | StyVar id -> 
      StyVar id
  | StyLet (id, s1, s2) -> 
      StyLet (id, expand_quantifiers s1, expand_quantifiers s2)
  | StyForall (op, var_name, qty, body, exclusions) ->
      (* First, recursively expand any nested quantifiers in the body *)
      let expanded_body = expand_quantifiers body in
      (* Then expand this quantifier *)
      expand_single_quantifier op var_name qty expanded_body exclusions
    

      
(* === End Quantifier Expansion Functions === *)

      

(* Preprocess session types to replace interface parameters with actual endpoint names *)
let preprocess_session_type endpoint_mapping (sty : Lang.session_type) : Lang.session_type =
  let replace_endpoint_in_msg_spec (msg_spec : Lang.message_specifier) : Lang.message_specifier =
    match Utils.StringMap.find_opt msg_spec.endpoint endpoint_mapping with
    | Some new_endpoint -> {msg_spec with endpoint = new_endpoint}
    | None -> msg_spec
  in

  let replace_in_atomic_action (action : Lang.atomic_action) : Lang.atomic_action =
    match action with
    | Lang.AtomBMsg msg_spec -> Lang.AtomBMsg (replace_endpoint_in_msg_spec msg_spec)
    | Lang.AtomNBMsg msg_spec -> Lang.AtomNBMsg (replace_endpoint_in_msg_spec msg_spec)
  in

  let rec replace_in_action_with_gap (action : Lang.atomic_action_with_gap) : Lang.atomic_action_with_gap =
    match action with
    | Lang.AtomDelay n -> Lang.AtomDelay n
    | Lang.AtomicAct atomic -> Lang.AtomicAct (replace_in_atomic_action atomic)
    | AtomTerminal sty -> AtomTerminal (preprocess_sty sty)
    | AtomConjunction actions -> AtomConjunction (List.map replace_in_atomic_action actions)
  
  and preprocess_sty (sty : Lang.session_type) : Lang.session_type =
    match sty with
    | Lang.StySeq (s1, s2) -> Lang.StySeq (preprocess_sty s1, preprocess_sty s2)
    | Lang.StyChoice (s1, s2) -> Lang.StyChoice (preprocess_sty s1, preprocess_sty s2)
    | Lang.StyFairChoice (s1, s2) -> Lang.StyFairChoice (preprocess_sty s1, preprocess_sty s2)
    | Lang.StyParallel (s1, s2) -> Lang.StyParallel (preprocess_sty s1, preprocess_sty s2)
    | Lang.StyFuture s -> Lang.StyFuture (preprocess_sty s)
    | Lang.StyAtom action -> Lang.StyAtom (replace_in_action_with_gap action)
    | Lang.StyXOffer offerings ->
        let process_offering (off : Lang.offering_session_type) : Lang.offering_session_type =
          {
            trigger = replace_in_action_with_gap off.trigger;
            continuation = Option.map preprocess_sty off.continuation;
          }
        in
        Lang.StyXOffer (List.map process_offering offerings)
    | Lang.StyFairXOffer offerings ->
        (match preprocess_sty (Lang.StyXOffer offerings) with
         | Lang.StyXOffer offerings -> Lang.StyFairXOffer offerings
         | other -> other)
    | Lang.StyOffer offerings ->
        let process_offering (off : Lang.offering_session_type) : Lang.offering_session_type =
          {
            trigger = replace_in_action_with_gap off.trigger;
            continuation = Option.map preprocess_sty off.continuation;
          }
        in
        Lang.StyOffer (List.map process_offering offerings)
    | Lang.StyOfferMatch (offerings, cases) ->
        let process_offering (off : Lang.offering_session_type) : Lang.offering_session_type =
          {
            trigger = replace_in_action_with_gap off.trigger;
            continuation = Option.map preprocess_sty off.continuation;
          }
        in
        let process_case (c : Lang.offer_match_case) : Lang.offer_match_case = {
          match_on = Option.map (List.map replace_endpoint_in_msg_spec) c.match_on;
          match_body = preprocess_sty c.match_body;
        } in
        Lang.StyOfferMatch (List.map process_offering offerings, List.map process_case cases)
    | Lang.StySkip -> Lang.StySkip
    | Lang.StyEnd id -> Lang.StyEnd id
    | Lang.StyRec (id, s) -> Lang.StyRec (id, preprocess_sty s)
    | Lang.StyVar id -> Lang.StyVar id
    | Lang.StyLet (id, s1, s2) -> Lang.StyLet (id, preprocess_sty s1, preprocess_sty s2)
    | Lang.StyForall (op, id, qty, sty_body, ex) ->
        let preprocessed_body = preprocess_sty sty_body in
        Lang.StyForall (op, id, qty, preprocessed_body, ex)
  in
  let preprocessed = preprocess_sty sty in
  (* After endpoint substitution, expand all quantifiers *)
  expand_quantifiers preprocessed

let expand_session_type_quantifiers (sty : Lang.session_type) : Lang.session_type =
  expand_quantifiers sty



(* Map a member's parameter names to pool endpoints, both ends of a used channel to its left end. *)
let map_member_endpoints (member : interface_mem_def ast_node) (inst : interface_instantiation)
    (param_names : identifier list) (pool_channels : channel_def ast_node list) : identifier Utils.string_map =
  let actual_endpoints = inst.params in
  let endpoints n = if n = 1 then "1 endpoint" else Printf.sprintf "%d endpoints" n in
  let given = List.length actual_endpoints in
  if List.length param_names <> given then
    raise (Except.TypeError [
      Text (Printf.sprintf "`%s` takes %s but %d %s given"
        inst.id (endpoints (List.length param_names)) given (if given = 1 then "was" else "were"));
      Except.codespan_local member.span;
      Note (Printf.sprintf "`%s` is declared with `(%s)`" inst.id (String.concat ", " param_names))
    ]);
  let pool_endpoints = List.concat_map (fun (chan : channel_def ast_node) ->
    [chan.d.endpoint_left; chan.d.endpoint_right]) pool_channels in
  List.iter (fun ep ->
    if not (List.mem ep pool_endpoints) then
      raise (Except.TypeError (
        [Text (Printf.sprintf "no endpoint named `%s` in this pool" ep);
         Except.codespan_local member.span;
         Note "the endpoints of a pool are the channels declared before `;`, e.g. `a -- b : ch;`"]
        @ Except.did_you_mean ep (List.map (fun e -> (e, "endpoint")) pool_endpoints)))
  ) actual_endpoints;
  let actual_endpoints_set = Utils.StringSet.of_list actual_endpoints in
  let relevant_unification_map = List.fold_left (fun map (chan : Lang.channel_def ast_node) ->
    let left_used = Utils.StringSet.mem chan.d.endpoint_left actual_endpoints_set in
    let right_used = Utils.StringSet.mem chan.d.endpoint_right actual_endpoints_set in
    if left_used || right_used then
      (* At least one endpoint is used - unify both to left *)
      Utils.StringMap.add chan.d.endpoint_right chan.d.endpoint_left map
    else
      map
  ) Utils.StringMap.empty pool_channels in
  let base_mapping = List.fold_left2 (fun map param_name actual_ep ->
    let unified_ep = match Utils.StringMap.find_opt actual_ep relevant_unification_map with
      | Some left_ep -> left_ep  (* actual_ep is a right endpoint, use left instead *)
      | None -> actual_ep        (* actual_ep is already a left endpoint or standalone *)
    in
    Utils.StringMap.add param_name unified_ep map
  ) Utils.StringMap.empty param_names actual_endpoints in
  Utils.StringMap.fold Utils.StringMap.add relevant_unification_map base_mapping

let build_endpoint_mapping
    (interface_member : interface_mem_def ast_node)
    (pool_channels : channel_def ast_node list)
    (session_defs : session_def ast_node list)
    : identifier Utils.string_map =
  match interface_member.d.interface_class_id with
  | Some intf_inst ->
      (match lookup_interface session_defs intf_inst.id with
      | Some interface_def ->
          let param_names = List.map (fun (ep : Lang.endpoint_def ast_node) -> ep.d.name) interface_def.d.params in
          map_member_endpoints interface_member intf_inst param_names pool_channels
      | None -> Utils.StringMap.empty)
  | None ->
      (* Both ends of a pool channel are one endpoint. *)
      List.fold_left (fun map (chan : Lang.channel_def ast_node) ->
        Utils.StringMap.add chan.d.endpoint_right chan.d.endpoint_left map)
        Utils.StringMap.empty pool_channels

(* Endpoints a session type exchanges messages on. *)
let rec endpoints_of_session_type sty =
  let of_action = function AtomBMsg m | AtomNBMsg m -> [ m.endpoint ] in
  let of_gap = function
    | AtomicAct a -> of_action a
    | AtomConjunction acts -> List.concat_map of_action acts
    | AtomTerminal s -> endpoints_of_session_type s
    | AtomDelay _ -> [] in
  let of_offering (off : offering_session_type) =
    of_gap off.trigger @ Option.fold ~none:[] ~some:endpoints_of_session_type off.continuation in
  match sty with
  | StySeq (a, b) | StyChoice (a, b) | StyFairChoice (a, b) | StyParallel (a, b) | StyLet (_, a, b) ->
      endpoints_of_session_type a @ endpoints_of_session_type b
  | StyFuture s | StyRec (_, s) -> endpoints_of_session_type s
  | StyAtom g -> of_gap g
  | StyOffer offs | StyXOffer offs | StyFairXOffer offs -> List.concat_map of_offering offs
  | StyOfferMatch (offs, cases) ->
      List.concat_map of_offering offs
      @ List.concat_map (fun (c : offer_match_case) -> endpoints_of_session_type c.match_body) cases
  | StyForall _ -> endpoints_of_session_type (expand_session_type_quantifiers sty)
  | StySkip | StyEnd _ | StyVar _ -> []

(* Multiparty endpoints are not supported yet. *)
let check_two_party_endpoints (pool_def : interface_pool_def ast_node) members =
  let uses = List.concat_map (fun ((sty : session_type ast_node), member) ->
    List.map (fun ep -> (ep, member)) (endpoints_of_session_type sty.d)) members
    |> List.sort_uniq compare in
  List.sort_uniq compare (List.map fst uses) |> List.iter (fun endpoint ->
    match List.filter_map (fun (ep, m) -> if ep = endpoint then Some m else None) uses with
    | _ :: _ :: third :: _ as users ->
        let span = match List.find_opt (fun ((_ : session_type ast_node), m) -> m = third) members with
          | Some (sty, _) -> sty.span
          | None -> pool_def.span in
        raise (Except.TypeError [
          Text (Printf.sprintf "endpoint `%s` in pool `%s` is used by %d members (%s), but an endpoint connects exactly two: multiparty endpoints are not supported yet"
            endpoint pool_def.d.pool_id (List.length users)
            (String.concat ", " (List.map (fun u -> "`" ^ u ^ "`") users)));
          Except.codespan_local span;
          Help "use a different endpoint for each pair of processes"])
    | _ -> ())

let preprocess_pool_for_compatibility ?(override = fun _ -> None)
    ?(proc_member = fun name _ ->
        raise (Except.internal_error ("no process given to infer the type of pool member " ^ name)))
    (pool_def : interface_pool_def ast_node)
    (session_defs : session_def ast_node list)
    : ((session_type ast_node) * identifier) list =

  let pool_channels = pool_def.d.pool_channels in
  
  List.filter_map (fun (intf_member : interface_mem_def ast_node) ->

    match intf_member.d.member_proc, intf_member.d.interface_def with
    | Some inst, _ ->
        (* A process member is typed by inference from its process. *)
        let param_names, session_ty = proc_member inst.id intf_member.span in
        let endpoint_mapping = map_member_endpoints intf_member inst param_names pool_channels in
        Some ({d = preprocess_session_type endpoint_mapping session_ty; span = intf_member.span},
              intf_member.d.inf_mem_id)
    | None, interface_def ->
    match interface_def with
    | Some session_ty ->
        let endpoint_mapping = build_endpoint_mapping intf_member pool_channels session_defs in
        (* A member may be given another type, e.g. one inferred from its process. *)
        let session_ty = Option.value ~default:session_ty (override intf_member.d.inf_mem_id) in
        let preprocessed_sty = preprocess_session_type endpoint_mapping session_ty in
        
        Some ({d = preprocessed_sty; span = intf_member.span}, intf_member.d.inf_mem_id)
    | None ->
        (match intf_member.d.interface_class_id with
        | Some intf_inst ->
            let interface_def = find_interface session_defs intf_inst.id intf_member.span in
            let endpoint_mapping = build_endpoint_mapping intf_member pool_channels session_defs in
            let session_ty =
              Option.value ~default:interface_def.d.body.d (override intf_member.d.inf_mem_id) in
            let preprocessed_sty = preprocess_session_type endpoint_mapping session_ty in
            Some ({d = preprocessed_sty; span = intf_member.span}, intf_member.d.inf_mem_id)
        | None ->
            (* The grammar gives every member a type, an interface or a process. *)
            raise (Except.internal_error ("pool member " ^ intf_member.d.inf_mem_id ^ " has no type"))
        )
  ) pool_def.d.interface_members
  |> fun members -> check_two_party_endpoints pool_def members; members

(* [spawn p.m] spawns the process of pool member m, with its endpoints. *)
let resolve_member_spawns (cunits : compilation_unit list) =
  let pools = List.concat_map (fun (c : compilation_unit) -> c.pools) cunits in
  List.iter (fun (c : compilation_unit) ->
    List.iter (fun (proc : proc_def) ->
      match proc.body with
      | Extern _ -> ()
      | Native body ->
          List.iter (fun (sp : spawn_def ast_node) ->
            match sp.d.proc, sp.d.interface_params with
            | "", Some [ ip ] ->
                let pool_ty = lookup_pool_ty_from_id ip.pid body.pool_insts sp.span in
                let pool_def = lookup_pool_inst_from_pools pool_ty pools sp.span in
                (match List.find_opt (fun (m : interface_mem_def ast_node) -> m.d.inf_mem_id = ip.pifc_id)
                         pool_def.d.interface_members with
                 | Some { d = { member_proc = Some inst; _ }; _ } -> sp.d.proc <- inst.id
                 | Some _ ->
                     raise (Except.TypeError [
                       Text (Printf.sprintf "`spawn %s.%s` needs a process member" ip.pid ip.pifc_id);
                       Except.codespan_local sp.span;
                       Note (Printf.sprintf "`%s` has an interface but no process; a process member is written `%s : proc p(...)`" ip.pifc_id ip.pifc_id);
                       Help (Printf.sprintf "name the process to spawn: `spawn <process>[%s.%s]`" ip.pid ip.pifc_id)])
                 | None -> no_member_error ip pool_def sp.span)
            | _ -> ()) body.spawns) c.procs) cunits
