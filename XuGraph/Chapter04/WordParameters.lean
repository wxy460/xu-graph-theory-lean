import XuGraph.Chapter04.LineConnectivity

namespace Xu
open Finset
open scoped Classical
namespace DGraph
variable {V W E F : Type*} {G : DGraph V E} {H : DGraph W F} (h : G.Isomorphic H)

include h

theorem Isomorphic.vertex_bound [Fintype V] [Fintype W] :
    H.vertexConnectivity ≤ G.vertexConnectivity := by
  obtain ⟨i⟩ := h
  have r := Fintype.card_congr i.vertex
  apply (Chain.gap_criterion (R := G.step) (k := H.vertexConnectivity)
    (by rw [r];exact Chain.connectivity_bound _)).mpr
  intro A B g
  let f := i.vertex.toEmbedding
  have t : Chain.Gap H.step (A.map f) (B.map f) := by
    refine ⟨g.left.map,g.right.map,?_,?_⟩
    · apply disjoint_left.mpr
      intro z w t
      obtain ⟨a,i,rfl⟩ := mem_map.mp w
      obtain ⟨b,j,eq⟩ := mem_map.mp t
      exact disjoint_left.mp g.disjoint i (f.injective eq ▸ j)
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
    exact fun m => g.missing a ha b hb ((i.arc _ _).mpr m)
  rw [r]
  simpa only [card_map] using t.bound

theorem Isomorphic.edge_bound [Fintype E] [Fintype F] :
    G.edgeConnectivity ≤ H.edgeConnectivity := by
  obtain ⟨i⟩ := h
  cases subsingleton_or_nontrivial W with
  | inl t =>
    haveI : Subsingleton V := i.vertex.injective.subsingleton
    rw [G.edge_subsingleton];omega
  | inr t =>
    apply H.k_edge_iff.mpr
    intro S a b
    obtain ⟨x,hx⟩ := a
    obtain ⟨y,hy⟩ := b
    obtain ⟨x,rfl⟩ := i.vertex.surjective x
    obtain ⟨y,rfl⟩ := i.vertex.surjective y
    have l := G.edge_le (x := x) (y := y) (S := i.vertex ⁻¹' S) hx hy
    refine l.trans_eq ?_
    unfold outSize
    apply Fintype.sum_equiv i.edge
    intro e
    simp only [Leaves,tail,head,i.map_ends,Set.mem_preimage]

theorem Isomorphic.connectivities [Fintype V] [Fintype W] [Fintype E] [Fintype F] :
    G.vertexConnectivity = H.vertexConnectivity ∧ G.edgeConnectivity = H.edgeConnectivity :=
  ⟨le_antisymm h.symm.vertex_bound h.vertex_bound,le_antisymm h.edge_bound h.symm.edge_bound⟩

end DGraph
variable {n d : ℕ}

theorem word_connectivities (hd : 2 ≤ d) (hn : 1 ≤ n) :
    (deBruijnWords d n hd hn).vertexConnectivity = d-1 ∧
    (deBruijnWords d n hd hn).edgeConnectivity = d-1 ∧
    (kautzWords d n hd hn).vertexConnectivity = d ∧
    (kautzWords d n hd hn).edgeConnectivity = d := by
  obtain ⟨a,b⟩ := (deBruijn_word_iso hd hn).connectivities
  obtain ⟨c,e⟩ := (kautz_word_iso hd hn).connectivities
  rw [← a,← b,← c,← e]
  exact ⟨(deBruijn_connectivity hd hn).1,(deBruijn_connectivity hd hn).2,kautz_connectivity hd hn⟩

end Xu
