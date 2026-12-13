import XuGraph.Chapter04.CostAlgorithms

namespace Xu
open FlowTable

namespace Figure419
abbrev T := Figure41.network
def b : Fin 12 → ℤ := ![2,4,4,2,5,1,1,3,2,2,1,2]
def g : Fin 12 → ℕ := ![6,2,0,3,3,1,1,0,0,4,3,1]
def cycle : List (Fin 12 × Bool) := [(7,true),(10,false),(11,true),(8,true)]
end Figure419

namespace TransportA
def T : FlowTable 3 7 where
  ends := ![(0,1),(0,2),(2,1),(1,4),(1,3),(2,3),(3,4)]
  limit := ![10,8,5,7,2,10,4]
  connected := by apply DGraph.connected_index;unfold DGraph.Adj DGraph.Arc;decide +kernel
def b : Fin 7 → ℤ := ![4,1,2,1,6,3,2]
def g : Fin 7 → ℕ := ![3,8,4,7,0,4,4]
end TransportA

namespace TransportB
def T : FlowTable 5 13 where
  ends := ![(0,1),(0,2),(1,2),(1,4),(2,5),(3,1),(3,2),(4,3),(5,3),(5,1),(5,4),(4,6),(5,6)]
  limit := ![2,1,3,3,3,3,3,3,3,3,3,1,2]
  connected := by apply DGraph.connected_index;unfold DGraph.Adj DGraph.Arc;decide +kernel
def b : Fin 13 → ℤ := ![0,0,4,2,2,3,6,1,5,3,2,0,0]
def g : Fin 13 → ℕ := ![2,1,1,1,2,0,0,0,0,0,0,1,2]
end TransportB

end Xu
