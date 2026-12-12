import XuGraph.Chapter03.DualTable
import XuGraph.Chapter03.BinaryRank

namespace Xu
open UGraph Finset
section
variable {V E : Type*} (G : UGraph V E) [DecidableEq V] [DecidableEq E]

abbrev routeOK (x : V) (L : List (E × V)) :=
  Rim.walk G x x L = true ∧ L ≠ [] ∧ (L.map Prod.snd).Nodup ∧ (L.map Prod.fst).Nodup

theorem route_cycle (x : V) (L : List (E × V)) (h : routeOK G x L) :
    Chain.CycleEdges G.step (L.map Prod.fst).toFinset := by
  obtain ⟨p,a,b⟩ := Rim.walk_sound G _ _ _ h.1
  refine ⟨x,p,⟨?_,?_,?_⟩,fun i => by rw [a];exact List.mem_toFinset⟩
  · rw [Chain.length,a,List.length_map]
    exact List.length_pos_iff.mpr h.2.1
  · rw [b];exact h.2.2.1
  rw [Chain.Trail,a];exact h.2.2.2

theorem route_block [Fintype V] (x : V) (L : List (E × V)) (h : routeOK G x L)
    (k : (L.map Prod.fst).toFinset.card = G.order) : G.Block := by
  have m : G.Hamiltonian := hamilton_edges_iff.mpr ⟨_,route_cycle G x L h,k⟩
  exact ⟨G.hamilton_connected m,G.hamilton_no_cut m⟩

end

namespace Figure324
set_option maxHeartbeats 2800000

def edges : Fin 9 → Fin 6 × Fin 6 :=
  ![(0,1),(0,2),(1,2),(0,4),(2,3),(1,5),(3,4),(3,5),(4,5)]
def coords : Fin 6 → Grid.Point := ![(28,24),(28,224),(100,124),(222,124),(294,24),(294,224)]
def other : Fin 9 → Fin 5 × Fin 5 :=
  ![(1,4),(0,1),(1,2),(0,4),(0,2),(2,4),(0,3),(2,3),(3,4)]
def places : Fin 5 → Grid.Point := ![(30,20),(30,228),(84,153),(133,89),(294,124)]

abbrev G := Grid.graph edges
abbrev H := Grid.graph other

theorem grids : Grid.test edges coords ∧ Grid.test other places := by
  constructor <;> decide +kernel

theorem block : G.Block :=
  route_block G 0 [(0,1),(2,2),(4,3),(7,5),(8,4),(3,0)] (by decide +kernel) (by decide)

def faces : Fin 5 → Rim (Fin 6) (Fin 9) := ![
  ⟨0,[(1,2),(4,3),(6,4),(3,0)],0,[(8,5,5),(7,5,5),(5,0,1),(2,0,1)]⟩,
  ⟨0,[(0,1),(2,2),(1,0)],3,[(5,8,5),(7,6,3),(4,6,3),(8,3,4),(6,3,4)]⟩,
  ⟨1,[(2,2),(4,3),(7,5),(5,1)],0,[(8,3,4),(6,3,4),(3,0,0),(1,0,0)]⟩,
  ⟨3,[(6,4),(8,5),(7,3)],0,[(4,1,2),(5,0,1),(3,0,0),(2,0,1),(1,0,0)]⟩,
  ⟨0,[(0,1),(5,5),(8,4),(3,0)],1,[(7,4,3),(6,4,3),(4,1,2),(2,1,2)]⟩]

theorem geometry (R : G.PlaneGraph) : R.Realizes H := by
  have a : ∀ i, Rim.valid G (faces i) := by decide +kernel
  have d : ∀ i j, (faces i).edges = (faces j).edges → i = j := by decide +kernel
  have m : ∀ i e, e ∈ (faces i).edges ↔ H.Inc e i := by unfold Inc;decide +kernel
  have t := R.euler block.1
  change 6 + R.faceCount = 9 + 2 at t
  obtain ⟨f,h,_⟩ := R.face_table _ a d (by rw [Fintype.card_fin];omega)
  exact R.realize_table f fun i e => (h i e).trans (m i e)

theorem duality : G.DualOn H := (geometry (Grid.drawing grids.1)).dualOn

def chosen : Finset (Fin 9) := {2,4,5,7}

theorem book : Chain.CycleEdges G.step chosen ∧ H.Bond chosen := by
  have c : Chain.CycleEdges G.step chosen := by
    rw [show chosen = (faces 2).edges by decide +kernel]
    exact (Rim.peripheral G (faces 2) (by decide +kernel)).1
  exact ⟨c,(duality _).mp c⟩

end Figure324
end Xu
