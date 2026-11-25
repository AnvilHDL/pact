open Lang
open EventGraph

(* Simplifies combinational logic. Removes redundant nodes.
  This includes:
    1) merging events belonging to branches that take 0 cycles
    2) merging events known to take 0 cycles (e.g., send/recv with static/dependent sync modes)
*)
module CombSimplPass = struct
    let ( .!() ) = Dynarray.get
    let ( .!()<- ) = Dynarray.set

  (* Creates a new union-find set. *)
  let create_ufs n = Dynarray.init n (fun i -> i)
  let rec find_ufs ufs i =
    if i < 0 || i >= Dynarray.length ufs then
      -1
    else (
      let f = ufs.!(i) in
      if f == i || f < 0 then (* < 0 for special use *)
        f
      else (
        let f = find_ufs ufs f in
        ufs.!(i) <- f;
        f
      )
    )

  (* This always merges hi into lo. *)
  let union_ufs ufs hi lo =
    let f_hi = find_ufs ufs hi in
    ufs.!(f_hi) <- lo

  let event_is_control_boundary ev =
    ev.is_recurse ||
    match ev.source with
    | `Recurse _ -> true
    | _ -> false

  let event_is_empty ev =
    ev.actions = [] && ev.sustained_actions = []

  let event_is_branch_root ev =
    match ev.source with
    | `Root (Some _) -> true
    | _ -> false

  let merge_pass_simpl_comb _config for_lt_check (ci : cunit_info) (graph : event_graph) event_ufs event_arr_old =
    let changed = ref false in
    List.rev graph.events
    |> List.iter (fun ev ->
      let do_src_transform src =
      match src with
      | `Branch (ev', {branches_val; _}) -> (
        let can_merge =
          not (event_is_control_boundary ev') &&
          List.for_all (fun e ->
            let e = Dynarray.get event_arr_old @@ find_ufs event_ufs e.id in
            let check_src src =
            match src with
            | `Root (Some (ep, br_side)) ->
              ep.id = ev'.id && (Option.get br_side.branch_event).id = ev.id
                && event_is_empty e && not (event_is_control_boundary e)
            | `Recurse _ -> false
            | _ -> false
            in check_src e.source
          )
          branches_val in
        if can_merge then (
          List.iter (fun e ->
            let e = Dynarray.get event_arr_old @@ find_ufs event_ufs e.id in
            union_ufs event_ufs e.id ev'.id;
          ) branches_val;
          union_ufs event_ufs ev.id ev'.id;
          changed := true
        )
      )
      | `Seq (ev', ((`Send (msg, _)) as delay)) | `Seq (ev', ((`Recv (msg, _)) as delay)) ->
        (* check if this msg takes any bit of time *)
        if (not for_lt_check) && not (event_is_control_boundary ev)
          && not (event_is_control_boundary ev') && not (event_is_branch_root ev') then (
          let msg_def = MessageCollection.lookup_message graph.messages msg ci.channel_classes |> Option.get in
          let kind = match delay with
            | `Send (_, k) | `Recv (_, k) -> k
          in
          (* Instantaneous ops take no time, so they collapse like static ones. *)
          let immediate =
            (not (CodegenPort.site_blocks msg_def kind))
            || (
              (
                match delay with
                | `Send _ -> true
                | `Recv _ -> false
              ) |> GraphAnalysis.message_is_immediate msg_def
            )
          in
          if immediate then (
            union_ufs event_ufs ev.id ev'.id;
            changed := true
          )
        )
      | `Recurse _ -> ()
      | _ -> ()
      in
      if not (event_is_control_boundary ev) then
        do_src_transform ev.source
    );
    !changed

  module IntMap = Map.Make(Int)
  let merge_pass_isomorphic _config _for_lt_check (_ci : cunit_info) (graph : event_graph) event_ufs _event_arr_old =
    let changed = ref false in
    let n = List.length graph.events in
    let merged_edges = Array.make n IntMap.empty in
    let lookup_edge ev n = (* look an edge from ev to n *)
      let ev'_id = find_ufs event_ufs ev.id in
      IntMap.find_opt n merged_edges.(ev'_id)
    in
    let add_edge ev n cur_ev =
      let ev'_id = find_ufs event_ufs ev.id in
      merged_edges.(ev'_id) <- IntMap.add n cur_ev.id merged_edges.(ev'_id)
    in
    List.rev graph.events
    |> List.iter (fun ev ->
      let do_src_transform src =
      match src with
      | `Seq (ev', `Cycles n) -> (
        match lookup_edge ev' n with
        | None -> add_edge ev' n ev
        | Some ev_m_id ->
          (* merge *)
          union_ufs event_ufs ev.id ev_m_id;
          changed := true
      )
      | `Recurse _ -> ()
      | _ -> ()
      in
      if not (event_is_control_boundary ev) then
        do_src_transform ev.source
    );
    !changed

  (* merge later to the same nodes *)
  let merge_pass_joint _config _for_lt_check (_ci : cunit_info) (graph : event_graph) event_ufs _event_arr_old =
    let changed = ref false in
    List.rev graph.events
    |> List.iter (fun ev ->
      let do_src_transform src =
      match src with
      | `Later (e1, e2) ->
        let e1'_id = find_ufs event_ufs e1.id
        and e2'_id = find_ufs event_ufs e2.id in
        if e1'_id = e2'_id then (
          union_ufs event_ufs ev.id e1'_id;
          changed := true
        )
      | `Recurse _ -> ()
      | _ -> () 
      in
      if not (event_is_control_boundary ev) then
        do_src_transform ev.source
    );
    !changed

  let merge_pass_isomorphic_branch ?(hoist_at_boundary=false) _config for_lt_check (_ci : cunit_info) (graph : event_graph) event_ufs event_arr_old =
    assert (not for_lt_check); (* this cannot be enabled for lifetime checks *)
    let changed = ref false in
    let n = List.length graph.events in
    assert (Dynarray.length event_ufs = n);
    let add_event source =
      let new_ev = {actions = []; sustained_actions = []; source; id = graph.last_event_id + 1;
        is_recurse = false; is_loop_terminal = false;
        outs = []; graph; preds = Utils.IntSet.empty; removed = false; session_type = None; origin = None} in
      graph.last_event_id <- new_ev.id;
      graph.events <- new_ev::graph.events;
      Dynarray.add_last event_ufs new_ev.id;
      Dynarray.add_last event_arr_old new_ev;
      assert (Dynarray.length event_ufs = new_ev.id + 1);
      new_ev
    in
    let find_event e =
      let f = find_ufs event_ufs e.id in
      event_arr_old.!(f)
    in
    let rec merge_branch ev ev_r br_info =
      let branches_val = List.map find_event br_info.branches_val in
      let try_merge_branch_root () =
        (* maintain the count of branch end seen, identified by the event id of
        the first side *)
        let new_branch_vals = ref [] in
        let branch_count = Hashtbl.create 2 in
        let merge_queue = Queue.create () in
        let add_branch e_p =
          if event_is_control_boundary e_p || not (event_is_empty e_p) then
            new_branch_vals := e_p::!new_branch_vals
          else (
            let check_src src =
              match src with
              | `Root (Some (e_root, br_side)) ->
                let fst_side = List.hd br_side.owner_branch.branches_to in
                (
                  match Hashtbl.find_opt branch_count fst_side.id with
                  | Some (cnt, el) ->
                    if cnt = 1 then
                      (* seen all branches, can add to queue *)
                      Queue.add e_root merge_queue;
                    Hashtbl.replace branch_count fst_side.id (cnt - 1, e_p::el)
                  | None ->
                    Hashtbl.replace branch_count fst_side.id ((List.length br_side.owner_branch.branches_to - 1), [e_p])
                )
              | `Recurse _ -> new_branch_vals := e_p::!new_branch_vals
              | _ -> new_branch_vals := e_p::!new_branch_vals
            in
            check_src e_p.source
          )
        in
        List.iter add_branch branches_val;
        while not @@ Queue.is_empty merge_queue do
          let e_root = Queue.pop merge_queue in
          add_branch e_root
        done;

        (* construct the new branch_vals *)
        let new_branch_vals = !new_branch_vals @
        (
          Hashtbl.to_seq branch_count
          |> Seq.map (fun (_, (cnt, li)) ->
            if cnt = 0 then
              []
            else
              li
          )
          |> List.of_seq |> List.concat
        ) in
        (
          match new_branch_vals with
          | [] -> failwith "Something went wrong!"
          | [e_root] when not (event_is_control_boundary e_root) ->
            (* can merge *)
            union_ufs event_ufs ev.id e_root.id;
            changed := true
          | _ ->
            if List.length new_branch_vals <> List.length br_info.branches_val then (
              br_info.branches_val <- new_branch_vals;
              changed := true
            )
        )
      in
      match hoist_delay ev ev_r br_info with
      | Some (new_ev_branch, new_ev_br_info) -> merge_branch new_ev_branch ev_r new_ev_br_info
      | None -> try_merge_branch_root ()
    (* When every branch ends in the same #n delay, join first and delay once. *)
    and hoist_delay ev ev_r br_info =
      let branches_val = List.map find_event br_info.branches_val in
      let ev_v = List.hd branches_val in
      let ev_l = List.tl branches_val in
      (* need to insert extra nodes *)
      match ev_v.source with
      | `Seq (_, `Cycles n) ->
        if event_is_empty ev_v && not (event_is_control_boundary ev_v) &&
          (* check that all are #n *)
          List.for_all (fun ev' ->
            let check_src src =
            match src with
            | `Seq (_, `Cycles m) -> n = m && event_is_empty ev' && not (event_is_control_boundary ev')
            | `Recurse _ -> false
            | _ -> false
            in
            check_src ev'.source
          ) ev_l then
        (
          (* create a new event *)
          let new_ev_branches_val = List.map
            (fun e ->
              let check_src src =
              match src with
              | `Seq (e', _) -> e'
              | _ -> failwith "Something went wrong!"
              in check_src e.source
            )
            branches_val in
          let new_ev_br_info = {br_info with branches_val = new_ev_branches_val} in
          let new_ev_src = `Branch (ev_r, new_ev_br_info) in
          let new_ev_branch = add_event new_ev_src in

          let new_ev_delay = add_event (`Seq (new_ev_branch, `Cycles n)) in

          (* merge nodes *)
          List.iter (fun e -> union_ufs event_ufs e.id new_ev_delay.id) branches_val;
          union_ufs event_ufs ev.id new_ev_delay.id;
          changed := true;
          Some (new_ev_branch, new_ev_br_info)
        ) else
          None
      | _ -> None
    in
    (* A join that ends the loop or triggers a recursion must stay its own
       event, so the hoist is done in place: the latest branch-end delay becomes
       the join of the branches and the boundary becomes the delay after it. *)
    let hoist_delay_at_boundary ev ev_r br_info =
      let branches_val = List.map find_event br_info.branches_val in
      let delay_of e =
        match e.source with
        | `Seq (e', `Cycles n) when event_is_empty e && not (event_is_control_boundary e) -> Some (e', n)
        | _ -> None
      in
      match List.map delay_of branches_val with
      | Some (_, n) :: _ as delays when List.for_all (function Some (_, m) -> m = n | None -> false) delays ->
        let ends = List.map (fun d -> fst (Option.get d)) delays in
        let last = List.fold_left (fun a e -> if e.id > a.id then e else a) (List.hd branches_val) branches_val in
        last.source <- `Branch (ev_r, {br_info with branches_val = ends});
        ev.source <- `Seq (last, `Cycles n);
        List.iter (fun e -> if e.id <> last.id then union_ufs event_ufs e.id last.id) branches_val;
        changed := true
      | _ -> ()
    in
    List.rev graph.events
    |> List.iter (fun ev ->
      match ev.source with
      | `Branch (ev_r, br_info) when not (event_is_control_boundary ev) ->
        merge_branch ev ev_r br_info
      | `Branch (ev_r, br_info) when hoist_at_boundary && ev.is_recurse ->
        hoist_delay_at_boundary ev ev_r br_info
      | _ -> ()
    );
    !changed

  let merge_pass_branch_fuse _config for_lt_check (_ci : cunit_info) (graph : event_graph) event_ufs event_arr_old =
    assert (not for_lt_check); (* can only be used for codegen *)
    let changed = ref false in
    List.iter (fun ev ->
      let do_src_transform src =
      match src with
      | `Branch (_, br_info) -> (
        List.iter (fun e ->
          let check_src src =
          match src with
          | `Branch _ -> (
            if event_is_empty e && not (event_is_control_boundary e) then
            (
              union_ufs event_ufs e.id ev.id;
              changed := true
            )
          )
          | `Recurse _ -> ()
          | _ -> ()
          in
          check_src e.source
        ) br_info.branches_val
      )
      | `Recurse _ -> ()
      | _ -> ()
      in
      if not (event_is_control_boundary ev) then
        do_src_transform ev.source
    ) graph.events;
    List.iter (fun ev ->
      let do_src_transform src =
      match src with
      | `Branch (_, br_info) -> (
        let f = find_ufs event_ufs ev.id in
        let new_br_val = List.filter_map (fun e ->
          let f_p = find_ufs event_ufs e.id in
          let p = event_arr_old.!(f_p) in
          if f_p = f then
            None
          else
            Some p
        ) br_info.branches_val in
        if f = ev.id then
          br_info.branches_val <- new_br_val
        else (
          (* need to merge *)
          let check_src src =
          match src with
          | `Branch (_, br_info') ->
            br_info'.branches_val <- new_br_val @ br_info'.branches_val
          | `Recurse _ -> failwith "Something went wrong!"
          | _ -> failwith "Something went wrong!"
          in  check_src event_arr_old.!(f).source;
        )
      )
      | `Recurse _ -> ()
      | _ -> ()
      in
      if not (event_is_control_boundary ev) then
        do_src_transform ev.source
    ) graph.events;
    !changed

  let merge_pass_triangle_fuse _config for_lt_check (_ci : cunit_info) (graph : event_graph) event_ufs event_arr_old =
    assert (not for_lt_check);
    let changed = ref false in
    List.rev graph.events
    |> List.iter (fun ev ->
      let do_src_transform src =
      match src with
      | `Later (e1, e2) ->
        let e1 = event_arr_old.!(find_ufs event_ufs e1.id) in
        let e2 = event_arr_old.!(find_ufs event_ufs e2.id) in
        if List.exists (fun e -> e.id = e1.id) @@ GraphAnalysis.imm_preds_nonrecursive e2 then (
          union_ufs event_ufs ev.id e2.id;
          changed := true
        ) else if List.exists (fun e -> e.id = e2.id) @@ GraphAnalysis.imm_preds_nonrecursive e1 then (
          union_ufs event_ufs ev.id e1.id;
          changed := true
        )
      | `Recurse _ -> ()
      | _ -> ()
      in
      if not (event_is_control_boundary ev) then
        do_src_transform ev.source
    );
    !changed

  let merge_pass_unbalanced_later _config for_lt_check (ci : cunit_info) (graph : event_graph) event_ufs event_arr_old =
    assert (not for_lt_check);
    let changed = ref false in
    List.rev graph.events
    |> List.iter (fun ev ->
      let do_src_transform src =
      match src with
      | `Later (e1, e2) ->
        let e1 = event_arr_old.!(find_ufs event_ufs e1.id) in
        let e2 = event_arr_old.!(find_ufs event_ufs e2.id) in
        let lookup_message msg = MessageCollection.lookup_message graph.messages msg ci.channel_classes in
        let order = GraphAnalysis.events_get_order graph.events lookup_message e1 e2 in
        (
          match order with
          | BeforeEq | Before | AlwaysEq ->
            union_ufs event_ufs ev.id e2.id;
            changed := true
          | AfterEq | After ->
            union_ufs event_ufs ev.id e1.id;
            changed := true
          | Unreachable ->
            failwith "Something went wrong!"
          | _ -> ()
        )
      | `Recurse _ -> ()
      | _ -> ()
      in
      if not (event_is_control_boundary ev) then
        do_src_transform ev.source
    );
    !changed


  let merge_pass_prune _config for_lt_check (_ci : cunit_info) (graph : event_graph) event_ufs _event_arr_old =
    assert (not for_lt_check);
    let changed = ref false in
    let n = List.length graph.events in
    let out_deg = Array.make n 0 in
    List.iter (fun e ->
      if out_deg.(e.id) = 0 && (event_is_empty e) && not (event_is_control_boundary e) then (
        (* remove *)
        union_ufs event_ufs e.id (-1);
        e.removed <- true;
        changed := true
      ) else (
        GraphAnalysis.imm_preds e
        |> List.iter (fun e' -> out_deg.(e'.id) <- out_deg.(e'.id) + 1)
      )
    ) graph.events;
    !changed

  let optimize_pass_merge merge_pass config for_lt_check (ci : EventGraph.cunit_info) changed graph =
    let graph = {graph with thread_id = graph.thread_id} in (* create a copy *)
    let event_ufs = create_ufs @@ List.length graph.events in

    let event_arr_old = List.rev graph.events |> Dynarray.of_list in
    if merge_pass config for_lt_check ci graph event_ufs event_arr_old then
    (
      changed := true;

      let event_n = List.length graph.events in (* note that new events might be created in merge_pass *)
      Dynarray.iteri (fun i ev ->
        let f = find_ufs event_ufs i in
        if f >= 0 && (event_is_control_boundary ev || event_is_control_boundary event_arr_old.!(f)) then
          assert (i = f)
      ) event_arr_old;
      let to_keep = Array.init event_n (fun i -> find_ufs event_ufs i = i) in
      (* Array.iteri (fun idx k -> Printf.eprintf "Keep %d = %b\n" idx k) to_keep; *)

      (* let events_to_keep_old = GraphAnalysis.toposort graph.events |> List.filter (fun e -> to_keep.(e.id)) in *)
      let event_arr_old = List.rev graph.events |> Array.of_list in
      let merged_nonrecursive_preds e =
        GraphAnalysis.imm_preds_nonrecursive e
        |> List.filter_map (fun pred ->
          let f = find_ufs event_ufs pred.id in
          if f < 0 || f = e.id then
            None
          else (
            assert (to_keep.(f));
            Some event_arr_old.(f)
          )
        )
      in
      let events_to_keep_old =
        List.filter (fun e -> to_keep.(e.id)) graph.events
        |> GraphAnalysis.toposort_with_preds
          merged_nonrecursive_preds
      in
      (* replace events that will be kept *)
      List.iteri
        (fun idx e ->
          assert (event_arr_old.(e.id).id = e.id);
          event_arr_old.(e.id) <- {e with id = idx; graph}
        )
        events_to_keep_old;
      let events_to_keep = List.map (fun e -> event_arr_old.(e.id)) events_to_keep_old in

      let rec replace_event_pat evp =
        List.map (fun (ev, dp) -> (replace_event ev, dp)) evp
      and replace_lifetime lt =
        {
          live = replace_event lt.live;
          dead = replace_event_pat lt.dead;
        }
      and replace_lowering_data td =
        {td with
          lt = replace_lifetime td.lt;
          reg_borrows = List.map (fun borrow ->
            {borrow with borrow_start = replace_event borrow.borrow_start}
          ) td.reg_borrows;
        }
      and replace_event ev =
        let f = find_ufs event_ufs ev.id in
        assert (f < 0 || to_keep.(f));
        if ev.removed || f < 0  then
          ev
        else
          event_arr_old.(f)
      in
      let replace_lvalue_info lval_info =
        let range_fst = match fst lval_info.lval_range.subreg_range_interval with
        | MaybeConst.NonConst td -> MaybeConst.NonConst (replace_lowering_data td)
        | _ -> fst lval_info.lval_range.subreg_range_interval in
        let range = (range_fst, snd lval_info.lval_range.subreg_range_interval) in
        {lval_info with lval_range = {lval_info.lval_range with subreg_range_interval = range}}
      in
      let replace_sa_type = function
        | Send (msg, td, k) -> Send (msg, replace_lowering_data td, k)
        | Recv (msg, k) -> Recv (msg, k)
      in
      let replace_branch_cond = function
        | TrueFalse -> TrueFalse
        | MatchCases cases ->
          MatchCases (List.map replace_lowering_data cases)
        | MatchCasesNoDefault cases ->
          MatchCasesNoDefault (List.map replace_lowering_data cases)
      in

      let merge_event old_id ev =
        let actions = List.map (fun (action: action Lang.ast_node) ->
          let d = match action.d with
          | DebugPrint (s, td_list) -> DebugPrint (s, List.map replace_lowering_data td_list)
          | RegAssign (lval_info, td) -> RegAssign (replace_lvalue_info lval_info, replace_lowering_data td)
          | DebugFinish -> DebugFinish
          | ImmediateRecv (msg, k) -> ImmediateRecv (msg, k)
          | ImmediateSend (msg, td, k) -> ImmediateSend (msg, replace_lowering_data td, k)
          in
          {action with d}
        ) ev.actions in
        let sustained_actions = List.map (fun (sa : sustained_action Lang.ast_node) ->
          let d = {
            until = replace_event sa.d.until;
            ty = replace_sa_type sa.d.ty;
          } in
          {sa with d}
        ) ev.sustained_actions in
        let replace_branch_info br_info =
          {
            branch_cond_v = replace_lowering_data br_info.branch_cond_v;
            branch_cond = replace_branch_cond br_info.branch_cond;
            branch_count = br_info.branch_count;
            branch_fair = br_info.branch_fair;
            branch_comm = br_info.branch_comm;
            branches_to = List.map replace_event br_info.branches_to;
            branches_val = List.map replace_event br_info.branches_val;
          }
        in
        let f = find_ufs event_ufs old_id in
        let (immediate_sa, sustained_actions) =
          List.partition (fun sa_span -> sa_span.d.until.id = event_arr_old.(f).id) sustained_actions in
        let actions = (
          List.map (fun sa_span ->
            match sa_span.d.ty with
            | Send (msg, td, k) -> { d = ImmediateSend (msg, td, k); span = sa_span.span }
            | Recv (msg, k) -> { d = ImmediateRecv (msg, k); span = sa_span.span }
          ) immediate_sa
        ) @ actions in
        if to_keep.(old_id) then (
          (* we just need to replace things *)
          ev.actions <- actions;
          ev.sustained_actions <- sustained_actions;
          let rec create_new_src src  = 
          (
          match src with
          | `Root None -> `Root None
          | `Root (Some (ev', br_side_info)) ->
            `Root (Some (
              replace_event ev',
              {br_side_info with
                branch_event = Option.map replace_event br_side_info.branch_event;
                owner_branch = replace_branch_info br_side_info.owner_branch;
              }
            ))
          | `Later (ev1, ev2) -> `Later (replace_event ev1, replace_event ev2)
          | `Seq (ev', d) -> `Seq (replace_event ev', d)
          | `Branch (ev', br_info) ->
            `Branch (replace_event ev', replace_branch_info br_info)
          | `Recurse (source, id) ->
            let ev = List.find (fun e -> e.id = id) graph.events in
            let replaced_event = replace_event ev in
            `Recurse (create_new_src source, replaced_event.id)
          | `Select (ev', grp) -> `Select (replace_event ev', grp)
          | `SelectJoin join_info -> (
            let new_join_info = {
              join_parent = replace_event join_info.join_parent;
              join_roots = List.map replace_event join_info.join_roots;
              join_nodes = List.map replace_event join_info.join_nodes;
              join_tag = join_info.join_tag;
            } in
            `SelectJoin new_join_info
          )
          )
          in
         let source' = create_new_src ev.source  in
          ev.source <- source'
        ) else (
          assert (f != old_id);
          let ev_f = event_arr_old.(f) in
          ev_f.actions <- Utils.list_unordered_join ev_f.actions actions;
          ev_f.sustained_actions <- Utils.list_unordered_join ev_f.sustained_actions sustained_actions;
          ev_f.is_recurse <- ev_f.is_recurse || ev.is_recurse; (* maintain terminal event *)
          ev_f.is_loop_terminal <- ev_f.is_loop_terminal || ev.is_loop_terminal;
          if Option.is_none ev_f.origin then ev_f.origin <- ev.origin
        )
      in
      List.iter2 (fun e_new e_old -> assert to_keep.(e_old.id); merge_event e_old.id e_new) events_to_keep events_to_keep_old; (* merge events to keep first *)
      Array.iteri (fun i e -> if not to_keep.(i) && find_ufs event_ufs i >= 0 then merge_event i e) event_arr_old; (* then merge the rest *)

      List.iter (fun ev ->
        List.iter (fun sa_span ->
          assert (ev.id <> sa_span.d.until.id)
        ) ev.sustained_actions;
        List.iter (fun e ->
          assert (e.id < ev.id)
        ) @@ GraphAnalysis.imm_preds_nonrecursive ev
      ) events_to_keep;

      graph.events <- List.rev events_to_keep;
      graph.last_event_id <- (List.length events_to_keep) - 1;
      graph
    ) else
      graph

  let optimize_pass (config : Config.compile_config) for_lt_check ci graph =
    let changed = ref true in
    let codegen_only min_opt_level merge_pass graph =
      if for_lt_check || config.opt_level < min_opt_level then
        graph
      else
        optimize_pass_merge merge_pass config for_lt_check ci changed graph
    in
    (* The lifetime check always gets these merges; without them it runs on a
       much larger graph. *)
    let basic min_opt_level merge_pass graph =
      if not for_lt_check && config.opt_level < min_opt_level then
        graph
      else
        optimize_pass_merge merge_pass config for_lt_check ci changed graph
    in
    let graph = ref graph in
    while !changed do
      changed := false;
      graph :=
        basic 1 merge_pass_simpl_comb !graph
        |> basic 1 merge_pass_isomorphic
        |> basic 1 merge_pass_joint
        |> codegen_only 1 merge_pass_isomorphic_branch
        |> codegen_only 1 merge_pass_isomorphic
        |> codegen_only 1 merge_pass_joint
        |> codegen_only 1 merge_pass_branch_fuse
        |> codegen_only 1 merge_pass_triangle_fuse
        |> codegen_only 1 merge_pass_prune
        |> codegen_only 2 merge_pass_unbalanced_later
        |> codegen_only 3 (merge_pass_isomorphic_branch ~hoist_at_boundary:true)
    done;
    !graph
end

let optimize config for_lt_check ci graph =
  CombSimplPass.optimize_pass config for_lt_check ci graph




let combinational_codegen (config : Config.compile_config) (graph : event_graph) (_ci : cunit_info) : event_graph = 
  if config.opt_level > 2 then (
    let last_event = List.hd (List.rev graph.events) in
    (* The loop must be the root followed by a bare one-cycle delay; a longer
       delay or an action there makes the thread sequential. *)
    let loop_delay_is_bare =
      match List.hd graph.events with
      | { source = `Seq (_, `Cycles 1); actions = []; sustained_actions = []; _ } -> true
      | _ -> false
    in
    if (((List.length graph.events) = 2) && loop_delay_is_bare && (List.is_empty last_event.sustained_actions)) then (
      let is_notregassign : bool = List.for_all (fun act ->
      match act.d with
        | RegAssign _ -> false
        | _ -> true
      ) last_event.actions in
      
      if is_notregassign then (
        let synth = List.for_all (fun a ->
          match a.d with
          | DebugFinish
          | DebugPrint _ -> (
            Except.warn [
              Except.Text "a debug action keeps this thread from being generated as combinational logic";
              Except.Label (None, a.span, "this debug action");
              Except.Note "without debug actions, the thread would be generated as combinational logic"
            ];
            false
          )
          | _ -> true
        ) last_event.actions in
        if synth then(
          CliOutput.status "Thread %d detected to be combinational" graph.thread_id;
          { graph with events = [last_event]; comb = true }
        )
        else graph
      )
      else graph
    )
    else (
      graph
    ) 
  )
  else graph
