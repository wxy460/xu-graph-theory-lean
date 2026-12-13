import XuGraph.Chapter07.TransitiveBounds
import XuGraph.Chapter07.CirculantExamples

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace UGraph

theorem regular_min [Fintype V] [Fintype E] [DecidableEq V] (G : UGraph V E)
    (r : G.Regular k) : G.minDegree = k := by
  rw [← G.symmetric_min]
  apply G.symmetric.regular_min
  exact fun x => ⟨(G.symmetric_degrees x).1.trans (r x),(G.symmetric_degrees x).2.trans (r x)⟩

end UGraph

namespace Circulant
variable [NeZero n] {S : Finset (Fin n)}

theorem lambda (h : 0 ∉ S) (c : (directed S).Connected) :
    (directed S).edgeConnectivity = S.card :=
  (DGraph.vertex_max_edge (simple h) ((connected h).mpr c) (transitive S)).trans
    ((directed S).regular_min (regular h))

theorem kappa (h : 0 ∉ S) (c : (directed S).Connected) (p : n.Prime) :
    (directed S).vertexConnectivity = S.card := by
  have r : Nat.Prime (directed S).order := by rwa [DGraph.order,Fintype.card_fin]
  exact (DGraph.prime_connectivity (simple h) ((connected h).mpr c)
    (transitive S) r).1.trans (lambda h c)

theorem graph_connected (h : 0 ∉ S) :
    (undirected S h).Connected ↔ divisor (steps S) = 1 := by
  rw [← strong_iff_gcd]
  unfold UGraph.Connected DGraph.Strong DGraph.Reaches
  rw [show (undirected S h).Adj = (directed (steps S)).Arc from
    funext fun _ => funext fun _ => propext (graph_arcs h _ _)]

def jumps : Finset (Fin 8) := {1,3,4}
theorem no_zero : 0 ∉ jumps := by decide
abbrev eight := undirected jumps no_zero

theorem split715 : Chain.Disconnects eight.symmetric.step {1,3,5,7} := by
  have g : Chain.Gap eight.symmetric.step {0,4} {2,6} := by
    refine ⟨by decide,by decide,by decide,fun x i y j f => ?_⟩
    have l := (adj no_zero x y).mp (eight.paired_arc.mp f)
    revert l
    simp only [mem_insert,mem_singleton] at i j
    rcases i with (rfl|rfl) <;> rcases j with (rfl|rfl) <;> decide
  exact ⟨0,2,DGraph.gap_separates g (by
    ext x
    simp only [mem_union,mem_compl,mem_insert,mem_singleton]
    omega) (by decide) (by decide)⟩

theorem figure715 [Fintype (graph jumps no_zero).edgeSet] :
    eight.Simple ∧ eight.Connected ∧ eight.VertexTransitive ∧ eight.Regular 5 ∧
    eight.KSeparator {1,3,5,7} ∧ eight.vertexConnectivity = 4 ∧
    eight.edgeConnectivity = 5 ∧ eight.minDegree = 5 := by
  have r : eight.Regular 5 := graph_regular no_zero
  have d := eight.regular_min r
  have s := simple_graph no_zero
  have c : eight.Connected := (graph_connected no_zero).mpr (by decide)
  have t := graph_transitive no_zero
  have i := UGraph.transit_lower s c t (by decide)
  rw [d] at i
  have j : eight.vertexConnectivity ≤ 4 := by
    rw [← eight.symmetric_vertex]
    exact split715.bound
  have k : eight.vertexConnectivity = 4 := le_antisymm j i
  refine ⟨s,c,t,r,UGraph.atom_separator.mpr ?_,k,(UGraph.transit_edge s c t).trans d,d⟩
  exact ⟨⟨eight.symmetric_strong.mpr c,split715⟩,by rw [eight.symmetric_vertex,k];decide⟩

theorem small_counter :
    let G := undirected (half 2) (half_zero 2)
    G.Complete ∧ G.Connected ∧ G.VertexTransitive ∧ G.vertexConnectivity = 1 ∧
    G.minDegree = 1 ∧ G.vertexConnectivity < (2*(G.minDegree+1)+2)/3 := by
  have a := complete_graph 2
  have c := (graph_connected (half_zero 2)).mpr (by decide)
  exact ⟨a,c,graph_transitive _,UGraph.complete_small_order a (by decide)⟩

theorem single_counter :
    let D := directed (∅ : Finset (Fin 1))
    D.Simple ∧ D.Strong ∧ D.VertexTransitive ∧ (∀ u v, D.Arc u v → ¬D.Arc v u) ∧
    D.minDegree = 0 ∧ D.vertexConnectivity = 0 ∧
    D.vertexConnectivity < (D.minDegree + 2) / 2 ∧
    D.vertexConnectivity < (2 * D.minDegree + 3) / 3 :=
  ⟨simple (notMem_empty _),DGraph.single_bounds (simple (notMem_empty _))⟩

end Circulant

end
end Xu
