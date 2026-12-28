open Lang

exception LiteralConversionError of Except.error_message

let bit_literal_of_string (s : string) : literal =
  let spl = String.split_on_char 'b' s in
  let base =  List.nth spl 1 |>
  String.fold_left (fun hm c -> if c = '0' then `Z0::hm else `Z1::hm) [] in
  let len = String.split_on_char '\'' s |> List.hd |> int_of_string in
  Binary (len, base)

let dec_literal_of_string (s : string) : literal =
  let digit_of_char = fun (c : char) : digit ->
    match c with
    | '0' -> `Z0
    | '1' -> `Z1
    | '2' -> `Z2
    | '3' -> `Z3
    | '4' -> `Z4
    | '5' -> `Z5
    | '6' -> `Z6
    | '7' -> `Z7
    | '8' -> `Z8
    | '9' -> `Z9
    | _ -> raise (LiteralConversionError [Text "Bad character in decimal literal!"])
  in
  let spl = String.split_on_char 'd' s in
  let base =  List.nth spl 1 |>
  String.fold_left (fun hm c -> let d = digit_of_char c in d::hm) [] in
  let len = String.split_on_char '\'' s |> List.hd |> int_of_string in
  Decimal (len, base)


let hex_literal_of_string (s : string) : literal =
  let hexit_of_char = fun (c : char) : hexit ->
    match c with
    | '0' -> `Z0
    | '1' -> `Z1
    | '2' -> `Z2
    | '3' -> `Z3
    | '4' -> `Z4
    | '5' -> `Z5
    | '6' -> `Z6
    | '7' -> `Z7
    | '8' -> `Z8
    | '9' -> `Z9
    | 'a' -> `Za
    | 'b' -> `Zb
    | 'c' -> `Zc
    | 'd' -> `Zd
    | 'e' -> `Ze
    | 'f' -> `Zf
    | 'A' -> `Za
    | 'B' -> `Zb
    | 'C' -> `Zc
    | 'D' -> `Zd
    | 'E' -> `Ze
    | 'F' -> `Zf
    | _ -> raise (LiteralConversionError [Text "Bad character in hexadecimal literal!"])
  in
  let spl = String.split_on_char 'h' s in
  let base =  List.nth spl 1 |>
  String.fold_left (fun hm c -> let d = hexit_of_char c in d::hm) [] in
  let len = String.split_on_char '\'' s |> List.hd |> int_of_string in
  Hexadecimal (len, base)

(* Appends an [else] block to an offer/xoffer as a wildcard arm. *)
let add_offer_else (arms : (offer_arm_type * expr_node) list)
                   (else_body : expr_node option) =
  match else_body with
  | None -> arms
  | Some body -> arms @ [(OfferAtom OfferWildcard, body)]

let warn_deprecated_wildcard_arm (span : code_span) =
  Except.warn [
    Text "the `#` offer arm is deprecated";
    Label (None, span, "this arm runs when no other arm can");
    Help "write it as an `else { ... }` block after the closing `}` of the offer"
  ]

(* A try decides within the cycle, so it takes only isend and irecv. *)
let reject_blocking_try (kw : string) (span : code_span) =
  raise (Except.TypeError [
    Text (Printf.sprintf "`try %s` is not allowed" kw);
    Label (None, span, Printf.sprintf "`%s` can wait for many cycles" kw);
    Note "a `try` decides in the cycle it starts whether the message goes through, so it takes only `isend` and `irecv`";
    Help (Printf.sprintf "write `try i%s`, which completes in this cycle or takes the `else` branch" kw)])

(* The order of an [xoffer] selector, by name. *)
let xoffer_order (name : string) (selector : string) (span : code_span) =
  match name with
  | "rotate" -> OrderRotate
  | "tree" -> OrderTree
  | _ ->
    raise (Except.TypeError [
      Text (Printf.sprintf "unknown `xoffer` order `%s`" name);
      Label (None, span, "expected `rotate` or `tree`");
      Note "`rotate` tries the arms in turn, starting from the one the selector names; `tree` picks among them like a binary-tree round-robin arbiter";
      Help (Printf.sprintf "write `xoffer rotate %s { ... }` or `xoffer tree %s { ... }`, or leave the order out to rotate" selector selector)])

(* A constructor applied to several values instead of one tuple. *)
let constructor_many_args (cs : constructor_spec) (args : expr_node list) (span : code_span) =
  let ctor = cs.variant_ty_name ^ "::" ^ cs.variant in
  raise (Except.TypeError [
    Text (Printf.sprintf "`%s` takes one value, but %d were given" ctor (List.length args));
    Label (None, span, "the values are separated by commas");
    Note "a variant that carries several values carries them as one tuple";
    Help (Printf.sprintf "pass the values as a tuple: `%s(%s)`" ctor (string_of_expr (Tuple args)))])

(* A message carries exactly one value; several are written as one tuple. *)
let message_payload (msg : string) (data : sig_type_chan_local list) (span : code_span) =
  match data with
  | [_] -> data
  | [] ->
    raise (Except.TypeError [
      Text (Printf.sprintf "message `%s` has no data type" msg);
      Label (None, span, "expected a data type and a lifetime");
      Help (Printf.sprintf "write `%s : (void@#1)` for a message that carries no value" msg)])
  | (first : sig_type_chan_local) :: _ ->
    let ty = string_of_data_type (`Tuple (List.map (fun (t : sig_type_chan_local) -> t.dtype) data)) in
    let lt = match first.lifetime.e with
      | `Cycles n -> Printf.sprintf "#%d" n
      | `Message_with_offset (m, 0, _) -> m
      | `Message_with_offset (m, n, _) -> Printf.sprintf "%s + %d" m n
      | `Eternal -> "eternal" in
    raise (Except.TypeError [
      Text (Printf.sprintf "message `%s` carries one value, but %d were given" msg (List.length data));
      Label (None, span, "the values are separated by commas");
      Note "a message that carries several values carries them as one tuple";
      Help (Printf.sprintf "declare a tuple type: `%s : (%s@%s)`" msg ty lt)])

(* Lifetimes end at or after a message, never before it. *)
let negative_lifetime_offset (msg : string) (n : int) (span : code_span) =
  raise (Except.TypeError [
    Text "a lifetime cannot end before a message";
    Label (None, span, Printf.sprintf "`%s - %d` ends %d cycle%s before `%s`" msg n n (if n = 1 then "" else "s") msg);
    Help (Printf.sprintf "write `%s` or `%s + n`" msg msg)])

(* A case of an offer match that names neither messages nor [_]. *)
let bad_offer_match_case (id : string) (span : code_span) =
  raise (Except.TypeError [
    Text (Printf.sprintf "`%s` is not a valid offer match case" id);
    Label (None, span, "expected a message, a set of messages, or `_`");
    Help "name the arms taken, e.g. `ep.req => ...` or `{ep.req, ep.ack} => ...`, or write `_ => ...` for every other combination"])

(* Spans of names in session types, collected while parsing a unit. *)
let session_refs : session_ref list ref = ref []

let record_session_ref (r : session_ref) = session_refs := r :: !session_refs

(** Returns the references recorded so far in source order, and clears them. *)
let take_session_refs () : session_ref list =
  let refs = List.rev !session_refs in
  session_refs := [];
  refs
