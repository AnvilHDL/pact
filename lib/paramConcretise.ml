open ParamEnv
open Lang

(* Substitutes int parameters in a size expression, folding it once closed. *)
let concretise_size_expr int_env pe =
  let rec subst pe =
    match pe with
    | PE_Int _ -> pe
    | PE_Id id -> (match concretise_and_get int_env (Param id) with Some n -> PE_Int n | None -> pe)
    | PE_Add (a, b) -> PE_Add (subst a, subst b)
    | PE_Sub (a, b) -> PE_Sub (subst a, subst b)
    | PE_Mul (a, b) -> PE_Mul (subst a, subst b)
    | PE_Div (a, b) -> PE_Div (subst a, subst b)
  in
  let rec eval pe =
    match pe with
    | PE_Int n -> Some n
    | PE_Id _ -> None
    | PE_Add (a, b) -> Option.bind (eval a) (fun x -> Option.map (fun y -> x + y) (eval b))
    | PE_Sub (a, b) -> Option.bind (eval a) (fun x -> Option.map (fun y -> x - y) (eval b))
    | PE_Mul (a, b) -> Option.bind (eval a) (fun x -> Option.map (fun y -> x * y) (eval b))
    | PE_Div (a, b) -> Option.bind (eval a) (fun x -> Option.bind (eval b) (fun y -> if y = 0 then None else Some (x / y)))
  in
  let pe' = subst pe in
  match eval pe' with
  | Some n -> Concrete n
  | None -> Expr pe'

let rec concretise_params int_env type_env params =
  List.map (fun p ->
    match p with
    | IntParamValue _ -> p
    | TypeParamValue dtype ->
      (
        match dtype with
        | `Named (ident, []) ->
          (* this is just an identifier, might also be an int param *)
          (
            match concretise_and_get int_env (Param ident) with
            | Some n -> IntParamValue n
            | None -> TypeParamValue (concretise_dtype_params int_env type_env dtype)
          )
        | _ -> TypeParamValue (concretise_dtype_params int_env type_env dtype)
      )
  ) params
and concretise_dtype_params int_env type_env (dtype : data_type) : data_type =
  match dtype with
  | `Array (v, n) ->
    let base_type = concretise_dtype_params int_env type_env v in
    let size = match n with
      | Expr pe -> concretise_size_expr int_env pe
      | _ -> Option.value (concretise int_env n) ~default:n in
    `Array (base_type, size)
  | `Named (ident, params) ->
    if params = [] then
      let t = Param ident in
      (
        match concretise_and_get type_env t with
        | Some v -> v
        | None -> dtype
      )
    else
      let params' = concretise_params int_env type_env params in
      `Named (ident, params')
  | `Record fields ->
    let fields' = List.map (fun ({d = (field_ident, field_dtype); _} as field : (identifier * data_type) ast_node) ->
                        {field with d = (field_ident, concretise_dtype_params int_env type_env field_dtype)})
                        fields
    in
    `Record fields'
  | `Variant (dtype_opt, variants) ->
    let variants' = List.map
            (fun ({d = (var_ident, var_dtype_opt, var_val_opt); _} as variant : (identifier * data_type option * literal option) ast_node) ->
              {variant with d = (
                var_ident,
                Option.map (concretise_dtype_params int_env type_env) var_dtype_opt,
                var_val_opt
              )})
            variants
            in
    let dtype_opt' = Option.map (concretise_dtype_params int_env type_env) dtype_opt in
    `Variant (dtype_opt', variants')
  | `Tuple elems_dtypes ->
    let elems_dtypes' = List.map (concretise_dtype_params int_env type_env) elems_dtypes in
    `Tuple elems_dtypes'
  | _ -> dtype

let string_of_param (p : param) =
  p.param_name ^ (match p.param_ty with IntParam -> " : int" | TypeParam -> " : type")

let check_param_count context params param_values =
  let expected = List.length params
  and actual = List.length param_values in
  if expected <> actual then (
    let parameter_word = if expected = 1 then "parameter" else "parameters" in
    let declared =
      if params = [] then Printf.sprintf "`%s` has no parameters" context
      else Printf.sprintf "`%s` is declared with `<%s>`" context
          (String.concat ", " (List.map string_of_param params))
    in
    raise (Except.TypeError [
      Text (Printf.sprintf "`%s` takes %d %s but %d %s given"
        context expected parameter_word actual (if actual = 1 then "was" else "were"));
      Note declared
    ])
  )

let build_param_envs context param_values params =
  check_param_count context params param_values;
  let int_env = create_env ()
  and type_env = create_env () in
  let vals_s = List.to_seq param_values
  and params_s = List.to_seq params in
  Seq.zip vals_s params_s
    |> Seq.iter
      (fun (v, p) ->
        match v, p.param_ty with
        | IntParamValue n, IntParam ->
          add_value p.param_name n int_env
        | TypeParamValue t, TypeParam ->
          add_value p.param_name t type_env
        | _ ->
          let kind = match p.param_ty with IntParam -> "an integer" | TypeParam -> "a type" in
          raise (Except.TypeError [
            Text (Printf.sprintf "parameter `%s` of `%s` must be %s" p.param_name context kind);
            Note (Printf.sprintf "`%s` is declared with `<%s>`" context
              (String.concat ", " (List.map string_of_param params)))
          ])
      );
  (int_env, type_env)

let concretise_proc param_values proc =
  if proc.params = [] then
    proc
  else (
    let (int_param_env, type_param_env) = build_param_envs proc.name param_values proc.params in
    let args = List.map
      (fun ({d = a; span} : endpoint_def ast_node) ->
        let params = concretise_params int_param_env type_param_env a.channel_params in
        {d = {a with channel_params = params}; span}
      ) proc.args in
    (
      match proc.body with
      | Extern _ -> proc
      | Native body ->
        let regs = List.map
          (fun {d = r; span} -> {d = {r with d_type = concretise_dtype_params int_param_env type_param_env r.d_type}; span})
          body.regs in
        let spawns = List.map
          (fun {d = sp; span} ->
            let compile_params = concretise_params int_param_env type_param_env sp.compile_params in
            {d = {sp with compile_params}; span}
          )
          body.spawns in
        let channels = List.map
          (fun {d = ch; span} ->
            let params = concretise_params int_param_env type_param_env ch.channel_params in
            {d = {ch with channel_params = params}; span}
          )
          body.channels in
        {proc with args; body = Native {body with regs; spawns; channels}}
    )
  )

let concretise_dtype context params param_values =
  let (int_param_env, type_param_env) = build_param_envs context param_values params in
  concretise_dtype_params int_param_env type_param_env

let concretise_message context params param_values (msg : Lang.message_def) =
  let (int_param_env, type_param_env) = build_param_envs context param_values params in
  let sig_types = List.map
    (fun (stype : Lang.sig_type_chan_local) ->
      {stype with dtype = concretise_dtype_params int_param_env type_param_env stype.dtype}
    )
    msg.sig_types
  in
  {msg with sig_types}


let concretise_array_dimm ?(macro_defs : Lang.macro_def list = []) context params param_values (dimm : Lang.array_dimensions) : array_dimm_concrete =
  let (int_param_env, _) = build_param_envs context param_values params in
  let lookup id =
    match ParamEnv.concretise_and_get int_param_env (ParamEnv.Param id) with
    | Some v -> v
    | None ->
    (* Fall back to a constant defined with `const`. *)
    match List.find_opt (fun (m : Lang.macro_def) -> m.id = id) macro_defs with
    | Some m -> m.value
    | None ->
      let candidates = ParamEnv.map_list (fun k _ -> (k, "parameter")) int_param_env
        @ List.map (fun (m : Lang.macro_def) -> (m.id, "constant")) macro_defs in
      raise (Except.TypeError (Except.Text (Printf.sprintf "no parameter or constant named `%s`" id)
        :: Except.did_you_mean id candidates
        @ [Except.Note "the size of a channel array is an integer, a constant, an integer parameter of the process, or an arithmetic expression over these"]))
  in
  (* Evaluate a compile-time param_expr by substituting params from the environment *)
  let rec eval_param_expr (pe : ParamEnv.param_expr) : int =
    match pe with
    | ParamEnv.PE_Int n -> n
    | ParamEnv.PE_Id id -> lookup id
    | ParamEnv.PE_Add (e1, e2) -> eval_param_expr e1 + eval_param_expr e2
    | ParamEnv.PE_Sub (e1, e2) -> eval_param_expr e1 - eval_param_expr e2
    | ParamEnv.PE_Mul (e1, e2) -> eval_param_expr e1 * eval_param_expr e2
    | ParamEnv.PE_Div (e1, e2) ->
        let d = eval_param_expr e2 in
        if d = 0 then raise (Except.TypeError [Text "division by zero in the size of a channel array"])
        else eval_param_expr e1 / d
  in
  let resolve_dim n =
    match n with
    | ParamEnv.Concrete v -> v
    | ParamEnv.Param id -> lookup id
    | ParamEnv.Expr pe -> eval_param_expr pe
  in
  let rec concretise_dimm dimm =
    match dimm with
    | Lang.OneDim n ->
        Lang.OneDimmension (resolve_dim n)
    | Lang.MultiDim (n, rest) ->
        let rest' = concretise_dimm rest in
        Lang.MultiDimmension (resolve_dim n, rest')
  in
  concretise_dimm dimm
