open HardyFrontEnd
open Syntax.SharedSyntax
open Syntax.Instant

type 'a arc_data = {
    arc_f : 'a hoare_pair;
        (* length of the shortest path to each edge of the graph from the initial node *)
        (* mutable arc_min_nb_instants : min_nb_instants; *)
        (* true if there is only one possible path from the source vertex.
      this means 
      *)
  }

type vertex_data = { v_min_nb_instants : min_nb_instants }

(* warning: this module is statefull! *)
module Make(B : BuchiSig.S)
    :
  BuchiSig.S
    with type init_val = B.t * B.t
     and type G.E.label =  B.G.E.label arc_data
     and type vdata = vertex_data 
    = struct
      
  (* /!\ make sure to always create vertices with the same argument order *)


  module Transition : Graph.Sig.ORDERED_TYPE_DFT with type t =  B.G.E.label arc_data = struct
    type t =  B.G.E.label arc_data

    let compare = Stdlib.compare

    let default : t =
      {
        arc_f = { requires = B.Transition.default ; ensures = B.Transition.default};
        (* arc_min_nb_instants = { nb_instant = 0; is_max = false }; *)
      }
  end

  (* returned graph *)
  module G =
    Graph.Imperative.Digraph.ConcreteLabeled
      (Graph.Util.CMPProduct (B.G.V) (B.G.V)) (Transition)

  type vdata = vertex_data

  module H = Hashtbl.Make (G.V)

  let vertices : vdata H.t = H.create 50
  let get_vdata = H.find vertices
  let set_vdata = H.replace vertices

  type init_val = B.t * B.t

  type t = G.t * G.V.t

  let is_start_node (v :G.V.t) =
    let l1, l2 = G.V.label v in
    B.is_start_node l1 && B.is_start_node l2

  let [@warning "-4"] get_edge_type (e : G.E.label) =
    let req = B.get_edge_type e.arc_f.requires
    and ens = B.get_edge_type e.arc_f.ensures in
    match (req, ens) with
    | Universal, Universal -> BuchiSig.Universal
    | _, Blocking -> Blocking
    | _ -> Unknown

  let pp_vertex fmt v =
    let l1, l2 = G.V.label v in
    Format.fprintf fmt "{pre_%a @, post_%a} @. %a"
      B.pp_vertex l1
      B.pp_vertex l2
      pp_min_nb_instant
     (get_vdata v).v_min_nb_instants

  let id_of_vertex v =
    let l1, l2 = G.V.label v in
    Format.asprintf "pre_%a_post_%a"
      B.pp_vertex l1
      B.pp_vertex l2

  let pp_edge fmt (e : G.E.label) = 
    match (e.arc_f.requires, e.arc_f.ensures) with
    (* | True, True -> "Σ" (* universal edge *)
    | True, _ -> Format.sprintf "ensures: %s @," e_s
    | _, True -> Format.sprintf "requires: %s @," r_s *)
    | _ -> Format.fprintf fmt "[%a] /@, [%a]" 
        B.pp_edge e.arc_f.requires 
        B.pp_edge e.arc_f.ensures

  let is_acceptant (v : G.vertex) : bool =
    let l1, l2 = G.V.label v in
    B.is_acceptant l1 && B.is_acceptant l2

  let refine_length ((a,init_node) : t) : unit =
    let module Bfs = Graph.Traverse.Bfs (G) in
    Bfs.iter_component
      (fun v ->
        let vdata = get_vdata v in
        let preds = G.pred a v in
        let get_min_nb_instants v = (get_vdata v).v_min_nb_instants in
        (* we already have the lowest possible number of instant, we just need to know if it is the exact length *)
        let is_max =
          (join_nb_instant (List.map get_min_nb_instants preds)).is_max
        in
        set_vdata v
          { v_min_nb_instants = { vdata.v_min_nb_instants with is_max } })
      a init_node

  (** Given two Buchi automata A and B, [create A B] returns a Buchi automaton C
      that is the synchronous parallel composition of A and B. Thus, a word is
      recognized by C iff it is recognized by both A and B. We make sure to keep
      the labels and remember their origin as it is crucial for our purposes *)
  let create (((assumes_a, init_a), (guarantees_a, init_g)):init_val) : t =  
    let product_g : t =
      (G.create ~size:B.G.(nb_vertex assumes_a + nb_vertex guarantees_a) (), (init_a,init_g))
    in

    let add_node n d =
      G.add_vertex (fst product_g) n;
      H.replace vertices n d
    in

    (* the first node is made up of the first node from both automata *)
    let init_h_length = { nb_instant = 0; is_max = false } in
    let init_node = (init_a, init_g) in
    add_node init_node { v_min_nb_instants = init_h_length };

    (* init queue with it *)
    let workq = Queue.create () in
    Queue.push init_node workq;

    while not (Queue.is_empty workq) do
      let curr_node = Queue.pop workq in

      let r, g = G.V.label curr_node in

      let curr_node_data = get_vdata curr_node in

      (* the new node is at the next instant *)
      let v_min_nb_instants =
        add_nb_instant 1 curr_node_data.v_min_nb_instants
      in

      let next_node_data = { v_min_nb_instants } in

      let [@warning "-4"] create_edge (r, g) =
        let next_node = B.G.(E.dst r, E.dst g) in
        (* add it to the list if not already treated 
        (mem_vertex will only check the label, not the vertex data, which is precisely what we want
          as any previous entry will have a smaller minimum instant due to the BFS )
        *)
        if not (G.mem_vertex (fst product_g) next_node) then (
          Queue.push next_node workq;
          add_node next_node next_node_data);
        (* make the curr_node -> new_node transition *)
        let arc_f = { requires = B.G.E.label r; ensures = B.G.E.label g } in
        let edge =
          G.E.create curr_node
            {
              arc_f;
              (* arc_min_nb_instants = curr_node_data.v_min_nb_instants *)
            }
            next_node
        in
        (match get_edge_type (G.E.label edge) with
        | Universal ->
            (* Format.printf
              "warning: product automaton contains a universal edge between \
               node '%s' and '%s' \n"
              (id_of_vertex curr_node) (id_of_vertex next_node) *)
            ()
        | Blocking ->
            (* Format.printf
              "warning: product automaton contains a blocking edge between \
               node '%s' and '%s' \n"
              (id_of_vertex curr_node) (id_of_vertex next_node) *)
            ()
        | _ -> ());
        G.add_edge_e (fst product_g) edge
      in

      (* make the product of the destination node of the transitions *)
      B.G.iter_succ_e
        (fun r -> B.G.iter_succ_e (fun g -> create_edge (r, g)) guarantees_a g)
        assumes_a r
    done;
    refine_length product_g;
    product_g
end
