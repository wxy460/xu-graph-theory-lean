import XuGraph.Chapter04.SmallConnectivity
import XuGraph.Chapter04.SeparatedSides
import XuGraph.Chapter02.ForestSize
import XuGraph.Chapter01.CycleExistence
import XuGraph.Chapter01.LineDiameter

namespace Xu
open Finset
variable {V E : Type*} [Fintype V] [Fintype E]

namespace DGraph
variable (D : DGraph V E)

theorem edge_total : D.order * D.edgeConnectivity ≤ D.size := by
  classical
  rw [← D.degree_sums.1]
  simpa only [sum_const,card_univ,smul_eq_mul,order] using
    (sum_le_sum (s := univ) (f := fun _ => D.edgeConnectivity) (g := D.outDegree)
      (fun v _ => D.edge_minDegree.trans ((D.min_lesser v).trans (min_le_left _ _))))

theorem complete_connectivity (c : D.Complete) : D.vertexConnectivity = D.order - 1 ∧
    D.edgeConnectivity = D.order - 1 := by
  classical
  have b := D.vertex_complete c.2
  exact ⟨b,le_antisymm (D.edge_minDegree.trans (D.simple_min_le c.1)) (b.ge.trans D.vertex_edge)⟩

theorem cycle_connectivity [Nontrivial V] (c : D.DirectedCycle) :
    D.vertexConnectivity = 1 ∧ D.edgeConnectivity = 1 := by
  have p : 1 ≤ D.vertexConnectivity := D.one_connected.mpr c.1
  have q := D.vertex_edge
  have t : D.size = D.order := Fintype.card_congr (Equiv.ofBijective _ c.2.1)
  have v : 0 < D.order := Fintype.card_pos
  have b : D.edgeConnectivity ≤ 1 := by
    apply Nat.le_of_mul_le_mul_left _ v
    rw [mul_one]
    exact D.edge_total.trans t.le
  omega

theorem tree_connectivity (c : D.Tree) : D.vertexConnectivity = 0 ∧ D.edgeConnectivity = 0 := by
  have p : D.size + 1 = D.order := (D.underlying.tree_size.mp c).2
  have t : D.edgeConnectivity < 1 := by
    by_contra! h
    have b := (Nat.mul_le_mul_left D.order h).trans D.edge_total
    omega
  have := D.vertex_edge
  omega

end DGraph

namespace UGraph
variable (G : UGraph V E)

theorem complete_connectivity (c : G.Complete) : G.vertexConnectivity = G.order - 1 ∧
    G.edgeConnectivity = G.order - 1 := by
  rw [← G.symmetric_vertex,← G.symmetric_edge]
  exact G.symmetric.complete_connectivity ⟨G.symmetric_simple c.1,fun x y d => G.paired_arc.mpr (c.2 x y d)⟩

theorem tree_connectivity [Nontrivial V] (c : G.Tree) :
    G.vertexConnectivity = 1 ∧ G.edgeConnectivity = 1 := by
  classical
  have p : 1 ≤ G.vertexConnectivity := G.one_connected.mpr c.1
  have e := (G.tree_size.mp c).2
  have m : G.minDegree < 2 := by
    by_contra! b
    have := (Nat.mul_le_mul_left G.order b).trans G.average_bounds.1
    omega
  have := G.whitney_bounds
  omega

omit [Fintype E] in
theorem hamilton_two (c : G.Hamiltonian) (b : 3 ≤ G.order) : G.KConnected 2 :=
  G.two_connected.mpr ⟨b,G.hamilton_connected c,G.hamilton_no_cut c⟩

theorem cycle_connectivity [DecidableEq V] (s : G.Simple) (c : G.Connected) (d : G.Regular 2)
    (b : 3 ≤ G.order) : G.vertexConnectivity = 2 ∧ G.edgeConnectivity = 2 := by
  obtain ⟨x,p,h,l,_⟩ := G.two_regular_spanning s c d
  have t : 2 ≤ G.vertexConnectivity := G.hamilton_two ⟨x,p,h,l⟩ b
  have a := G.whitney_bounds
  have m : G.minDegree ≤ 2 := (inf'_le G.degree (mem_univ x)).trans (d _).le
  omega

end UGraph

namespace EmptyThree
def graph : UGraph (Fin 3) Empty := ⟨inferInstance,Empty.elim⟩

theorem disconnected_cut : graph.LambdaCut {0} ∧ ¬graph.Joined ({0}ᶜ : Set (Fin 3)) := by
  have a : ({0} : Set (Fin 3)).Nonempty := ⟨0,rfl⟩
  have b : ({0}ᶜ : Set (Fin 3)).Nonempty := ⟨1,by decide⟩
  refine ⟨⟨a,b,le_antisymm ?_ (graph.edge_le a b)⟩,fun h => ?_⟩
  · simp [graph,UGraph.cutFin]
  have t : graph.StableOn {0}ᶜ (· = 1) := by
    rintro u _ v _ ⟨e,_⟩
    exact isEmptyElim e
  exact (show (2 : Fin 3) ≠ 1 by decide)
    (h _ t 1 (by decide) 2 (by decide) rfl)

end EmptyThree
end Xu
