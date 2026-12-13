import XuGraph.Chapter07.BoxNetworks
import XuGraph.Chapter04.CubeConnectivity
import XuGraph.Chapter04.ConnectivityExamples

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}
  {u v w : W} {D : DGraph V E} {J : DGraph W F}

namespace Boxes
variable {A B S : Finset (V × W)} {T : Finset V} {U : Finset W}

theorem transport_vertex [Fintype V] [Fintype W] (f : V ≃ W)
    (h : ∀ x y, G.Adj x y ↔ H.Adj (f x) (f y)) :
    G.vertexConnectivity ≤ H.vertexConnectivity := by
  have b := Chain.connectivity_bound G.step
  rw [Fintype.card_congr f] at b
  apply (Chain.gap_criterion b).mpr
  intro A B g
  let i := f.symm.toEmbedding
  have t : Chain.Gap G.step (A.map i) (B.map i) := by
    refine ⟨g.left.map,g.right.map,?_,?_⟩
    · apply disjoint_left.mpr
      intro a j k
      obtain ⟨x,p,rfl⟩ := mem_map.mp j
      exact disjoint_left.mp g.disjoint p ((mem_map' i).mp k)
    intro x j y k r
    obtain ⟨u,p,rfl⟩ := mem_map.mp j
    obtain ⟨v,q,rfl⟩ := mem_map.mp k
    apply g.missing _ p _ q
    change H.Adj u v
    simpa [i] using (h _ _).mp r
  have l := t.bound
  rw [card_map,card_map,Fintype.card_congr f] at l
  exact l

open CubeRoutes SimpleGraph

abbrev bit := UGraph.asGraph (completeGraph Bool)

theorem bit_valid : MaxConnected bit ∧ bit.minDegree = 1 := by
  have c : bit.Complete := ⟨UGraph.asGraph_simple _,fun _ _ h => (UGraph.asGraph_adj _ _ _).mpr h⟩
  have a : bit.vertexConnectivity = 1 := (bit.complete_connectivity c).1
  have b := bit.whitney_bounds
  have d : bit.order = 2 := Fintype.card_bool
  have u := degree_order c.1
  exact ⟨⟨c.1,by omega,by omega⟩,by omega⟩

theorem add_coordinate (n : ℕ) :
    (bit.cartesian (graph n)).vertexConnectivity ≤ (graph (n+1)).vertexConnectivity := by
  apply transport_vertex (cubeProduct n).toEquiv
  intro x y
  rw [UGraph.cartesian_adj,bit,graph,UGraph.asGraph_adj,UGraph.asGraph_adj,UGraph.asGraph_adj]
  change _ ↔ (cube (n+1)).Adj (cubeProduct n x) (cubeProduct n y)
  rw [(cubeProduct n).map_rel_iff]
  exact or_congr Iff.rfl and_comm

theorem cube_valid (n : ℕ) : MaxConnected (graph (n+1)) := by
  have s := UGraph.asGraph_simple (cube (n+1))
  have b := (graph (n+1)).whitney_bounds
  refine ⟨s,le_antisymm (b.1.trans b.2) ?_,by rw [minimum]; omega⟩
  clear s b
  rw [minimum]
  induction n with
  | zero =>
    obtain ⟨f⟩ := cube_one
    have a := transport_vertex (G := bit) (H := graph 1) f.toEquiv
      (fun x y => by
        rw [bit,graph,UGraph.asGraph_adj,UGraph.asGraph_adj]
        exact f.map_rel_iff.symm)
    rw [bit_valid.1.2.1,bit_valid.2] at a
    exact a
  | succ n ih =>
    have l := (graph (n+1)).whitney_bounds
    have v : MaxConnected (graph (n+1)) := by
      refine ⟨UGraph.asGraph_simple _,le_antisymm (l.1.trans l.2) ?_,?_⟩
      · rwa [minimum]
      rw [minimum]
      omega
    have h := add_coordinate (n+1)
    rw [(add_pair bit_valid.1 v).1,bit_valid.1.2.1,bit_valid.2] at h
    omega

theorem cube_connectivity (n : ℕ) (h : 1 ≤ n) :
    (graph n).vertexConnectivity = n ∧ (graph n).edgeConnectivity = n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact ⟨(cube_valid m).2.1.trans (minimum _),(cube_valid m).edge.trans (minimum _)⟩

end Boxes

end
end Xu
