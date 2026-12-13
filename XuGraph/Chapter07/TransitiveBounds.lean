import XuGraph.Chapter07.AtomNeighbors
import XuGraph.Chapter04.ConnectivityExamples
import XuGraph.Chapter04.RealizationBounds

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace UGraph
variable [Fintype V] {A B C S : Finset V}

theorem atom_exists (s : G.Simple) (c : G.Connected) (n : ¬G.Complete) :
    ∃ A, G.KAtom A := by
  apply DGraph.has_atom (G.symmetric_strong.mpr c)
  by_contra! g
  exact n ⟨s,fun x y e => G.paired_arc.mp (g _ _ e)⟩

theorem separator_multiple (s : G.Simple) (c : G.Connected) (t : G.VertexTransitive)
    (n : ¬G.Complete) : ∃ r, 2 ≤ r ∧ G.vertexConnectivity = r * G.atomicNumber := by
  obtain ⟨A,a⟩ := atom_exists s c n
  exact a.multiple t

theorem complete_no_atoms (h : G.Complete) :
    (∀ A, ¬G.KAtom A) ∧ G.atomicNumber = 0 :=
  ⟨fun _ a => DGraph.no_atom_complete (fun u v i => G.paired_arc.mpr (h.2 u v i)) a,
    DGraph.atomic_complete (fun u v i => G.paired_arc.mpr (h.2 u v i))⟩

variable [Fintype E] [DecidableEq V]

theorem transit_edge (s : G.Simple) (c : G.Connected) (t : G.VertexTransitive) :
    G.edgeConnectivity = G.minDegree := by
  rw [← G.symmetric_edge,← G.symmetric_min]
  exact DGraph.vertex_max_edge (G.symmetric_simple s) (G.symmetric_strong.mpr c)
    (transit_symmetric.mp t)

theorem KAtom.degree_upper (a : G.KAtom A) (s : G.Simple) :
    G.minDegree + 1 ≤ G.vertexConnectivity + G.atomicNumber := by
  have h := DGraph.Fragment.degree_bound (G.symmetric_simple s) a.1
  rw [G.symmetric_min,G.symmetric_vertex,a.2] at h
  exact h

omit [Fintype E] [DecidableEq V] in
theorem KAtom.two_or_more (a : G.KAtom A) (t : G.VertexTransitive) :
    2 * G.atomicNumber ≤ G.vertexConnectivity := by
  obtain ⟨r,l,h⟩ := a.multiple t
  exact (Nat.mul_le_mul_right _ l).trans h.ge

theorem transit_lower (s : G.Simple) (c : G.Connected) (t : G.VertexTransitive)
    (q : 3 ≤ G.order) : (2 * (G.minDegree + 1) + 2) / 3 ≤ G.vertexConnectivity := by
  by_cases h : G.Complete
  · have := (G.complete_connectivity h).1
    have := G.simple_min_le s
    omega
  obtain ⟨A,a⟩ := atom_exists s c h
  have := a.degree_upper s
  have := a.two_or_more t
  omega

theorem transit_small (s : G.Simple) (c : G.Connected) (t : G.VertexTransitive)
    (v : G.minDegree ∈ ({2,3,4,6} : Finset ℕ)) : G.vertexConnectivity = G.minDegree := by
  have i := G.simple_min_le s
  obtain ⟨u,w⟩ := G.whitney_bounds
  by_cases h : G.Complete
  · have := (G.complete_connectivity h).1
    omega
  obtain ⟨A,a⟩ := atom_exists s c h
  have := a.degree_upper s
  have := a.two_or_more t
  simp only [mem_insert,mem_singleton] at v
  obtain ⟨r,l,k⟩ := a.multiple t
  by_contra ne
  rw [show G.atomicNumber = 2 by omega] at k
  omega

theorem complete_small_order (h : G.Complete) (q : G.order ≤ 2) :
    G.vertexConnectivity = G.order - 1 ∧ G.minDegree = G.order - 1 ∧
    G.vertexConnectivity < (2 * (G.minDegree + 1) + 2) / 3 := by
  obtain ⟨a,b⟩ := G.complete_connectivity h
  have := G.whitney_bounds.2
  have := G.simple_min_le h.1
  omega

end UGraph

end
end Xu
