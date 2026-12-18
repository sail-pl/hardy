type 'a arc_data = { arc_f : 'a FrontParser.SharedSyntax.hoare_pair; }
type vertex_data = { v_min_nb_instants : FrontParser.Specification.InstantSyntax.min_nb_instants; }

module Make : (B : BuchiSig.S) -> BuchiSig.S with 
    type init_val = B.t * B.t and 
    type G.E.label =  B.G.E.label arc_data and 
    type vdata = vertex_data 