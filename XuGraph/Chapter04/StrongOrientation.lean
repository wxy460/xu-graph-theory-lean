import XuGraph.Chapter01.EulerCriteria
import XuGraph.Chapter04.OrientationQuotas
import XuGraph.Chapter04.PrescribeOutdegree

namespace Xu.UGraph
open Finset
open scoped Classical
variable {V E : Type*} {G : UGraph V E} {D : DGraph V E} [Fintype E] {k : ℕ}

theorem k_edge_iff (G : UGraph V E) [Nontrivial V] :
    G.KEdgeConnected k ↔ ∀ S : Set V, S.Nonempty → Sᶜ.Nonempty → k ≤ (G.cutFin S).card := by
  rw [KEdgeConnected,← G.symmetric_edge,← DGraph.KEdgeConnected,G.symmetric.k_edge_iff]
  simp_rw [G.symmetric_cut]

theorem IsOrientation.twice (o : G.IsOrientation D) (h : D.KEdgeConnected k) :
    G.KEdgeConnected (2*k) := by
  cases subsingleton_or_nontrivial V
  · unfold DGraph.KEdgeConnected at h
    rw [D.edge_subsingleton] at h
    unfold KEdgeConnected
    omega
  apply G.k_edge_iff.mpr
  intro S i j
  have a := D.k_edge_iff.mp h S i j
  have b := D.k_edge_iff.mp h Sᶜ j (by rwa [compl_compl])
  rw [D.complement_out] at b
  rw [← (show D.underlying = G from o),D.underlying_cut_size]
  omega

variable [Fintype V]

theorem IsOrientation.balanced_edge [DecidableEq V] (o : G.IsOrientation D) (b : D.Balanced)
    (h : G.KEdgeConnected (2*k)) : D.KEdgeConnected k := by
  cases subsingleton_or_nontrivial V
  · rw [KEdgeConnected,← G.symmetric_edge,DGraph.edge_subsingleton] at h
    unfold DGraph.KEdgeConnected
    omega
  apply D.k_edge_iff.mpr
  intro S i j
  have a := G.k_edge_iff.mp h S i j
  rw [← (show D.underlying = G from o),D.underlying_cut_size,← D.balanced_iff.mp b S i] at a
  omega

theorem euler_orientation (G : UGraph V E) (e : G.Eulerian) (h : G.KEdgeConnected (2*k)) :
    ∃ D : DGraph V E, G.IsOrientation D ∧ D.Eulerian ∧ D.KEdgeConnected k := by
  obtain ⟨c,v⟩ := G.euler_iff.mp e
  obtain ⟨D,o,b⟩ := G.even_iff_balanced_orientation.mp v
  refine ⟨D,o,D.euler_iff.mpr ⟨D.connected_underlying.mpr ?_,b⟩,o.balanced_edge b h⟩
  rwa [show D.underlying = G from o]

theorem nash_williams_orientation (G : UGraph V E) (h : G.KEdgeConnected (2*k)) :
    ∃ D : DGraph V E, G.IsOrientation D ∧ D.KEdgeConnected k := by
  obtain ⟨w,t,p,l⟩ := G.quota_exists h
  obtain ⟨D,o,d⟩ := G.prescribe_outdegree t p
  refine ⟨D,o,?_⟩
  cases subsingleton_or_nontrivial V
  · rw [KEdgeConnected,← G.symmetric_edge,DGraph.edge_subsingleton] at h
    unfold DGraph.KEdgeConnected
    omega
  apply D.k_edge_iff.mpr
  rintro S ⟨x,u⟩ ⟨y,v⟩
  have a := l S.toFinset ⟨x,Set.mem_toFinset.mpr u⟩
    ⟨y,mem_compl.mpr (fun z => v (Set.mem_toFinset.mp z))⟩
  rw [← funext d,D.sum_out_internal,show D.underlying = G from o,Set.coe_toFinset] at a
  exact Nat.le_of_add_le_add_left a

theorem orientation_iff (G : UGraph V E) :
    (∃ D : DGraph V E, G.IsOrientation D ∧ D.KEdgeConnected k) ↔ G.KEdgeConnected (2*k) :=
  ⟨by rintro ⟨D,o,h⟩; exact o.twice h,G.nash_williams_orientation⟩

theorem robbins (G : UGraph V E) (h : G.KEdgeConnected 2) :
    ∃ D : DGraph V E, G.IsOrientation D ∧ D.KEdgeConnected 1 ∧ D.Strong := by
  obtain ⟨D,o,r⟩ := G.nash_williams_orientation (k := 1) h
  refine ⟨D,o,r,?_⟩
  cases subsingleton_or_nontrivial V
  · unfold DGraph.KEdgeConnected at r
    rw [D.edge_subsingleton] at r
    omega
  exact D.strong_iff_edge_one.mpr r

end Xu.UGraph
