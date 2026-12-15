import XuGraph.Chapter07.ReplacementCuts

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}
  {u v w : W} {D : DGraph V E} {J : DGraph W F}

namespace Replacement
variable (P : Ports G W) (H : UGraph W F) {S : Set (V × W)}
  [Fintype V] [Fintype E] [Fintype F]

omit [Fintype V] in
theorem cut_bound [Nontrivial V] :
    k ≤ G.edgeConnectivity ↔ ∀ T : Set V, T.Nonempty → Tᶜ.Nonempty → k ≤ (G.cutFin T).card := by
  rw [← G.symmetric_edge,← DGraph.KEdgeConnected,G.symmetric.k_edge_iff]
  simp_rw [G.symmetric_cut]

theorem exterior_lower (i : S.Nonempty) (j : Sᶜ.Nonempty) (a : ∀ x, uniform S x) :
    G.edgeConnectivity ≤ ((graph P H).cutFin S).card := by
  let u := H.vertices.some
  let T : Set V := {x | (x,u) ∈ S}
  have q : S = Prod.fst ⁻¹' T := by
    ext ⟨x,v⟩
    exact a x v u
  obtain ⟨⟨x,v⟩,l⟩ := i
  obtain ⟨⟨y,w⟩,r⟩ := j
  rw [q,union_cut]
  exact G.edge_le ⟨x,(a x v u).mp l⟩ ⟨y,fun b => r ((a y w u).mpr b)⟩

theorem lower [Nontrivial V] : min G.edgeConnectivity H.edgeConnectivity ≤
    (graph P H).edgeConnectivity := by
  letI := H.vertices
  apply cut_bound.mpr
  intro S i j
  by_cases h : ∃ x, split S x
  · obtain ⟨x,h⟩ := h
    exact (min_le_right _ _).trans (layer_lower P H h)
  exact (min_le_left _ _).trans (exterior_lower P H i j fun x =>
    constant_iff.mpr (fun t => h ⟨x,t⟩))

theorem upper_outer [Nontrivial V] : (graph P H).edgeConnectivity ≤ G.edgeConnectivity := by
  apply cut_bound.mpr
  rintro T ⟨x,i⟩ ⟨y,j⟩
  rw [← union_cut P H T]
  exact (graph P H).edge_le ⟨(x,H.vertices.some),i⟩ ⟨(y,H.vertices.some),j⟩

variable [Fintype W] [DecidableEq V] [DecidableEq W]

theorem min_eq : (graph P H).minDegree = H.minDegree + 1 := by
  letI := H.vertices
  letI := G.vertices
  obtain ⟨u,_,h⟩ := Finset.exists_mem_eq_inf' univ_nonempty H.degree
  change _ = univ.inf' univ_nonempty H.degree + 1
  apply le_antisymm
  · rw [h]
    exact (inf'_le (graph P H).degree (mem_univ (G.vertices.some,u))).trans_eq (degree P H _)
  apply le_inf' univ_nonempty
  intro p _
  rw [degree]
  exact Nat.add_le_add_right (inf'_le _ (mem_univ _)) _

theorem upper [Nontrivial V] :
    (graph P H).edgeConnectivity ≤ min G.edgeConnectivity (H.minDegree+1) :=
  le_min (upper_outer P H) ((graph P H).whitney_bounds.2.trans_eq (min_eq P H))

theorem bounds [Nontrivial V] :
    min G.edgeConnectivity H.edgeConnectivity ≤ (graph P H).edgeConnectivity ∧
    (graph P H).edgeConnectivity ≤ min G.edgeConnectivity (H.minDegree+1) :=
  ⟨lower P H,upper P H⟩

end Replacement

end
end Xu
