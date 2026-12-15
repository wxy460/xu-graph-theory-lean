import XuGraph.Chapter07.ReplacementBounds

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

theorem single_layer (h : split S x)
    (l : ((graph P H).cutFin S).card ≤ H.edgeConnectivity) :
    ∀ a ∈ (graph P H).cut S, ∃ f, a = .inr (x,f) := by
  let inc : F ↪ E ⊕ V × F :=
    ⟨fun f => .inr (x,f),fun _ _ t => (Prod.mk.inj (Sum.inr.inj t)).2⟩
  have eq : (H.cutFin (layer S x)).map inc = (graph P H).cutFin S := by
    apply eq_of_subset_of_card_le
    · intro a i
      obtain ⟨f,j,rfl⟩ := mem_map.mp i
      exact (graph P H).mem_cutFin.mpr ((local_mem P H).mpr (H.mem_cutFin.mp j))
    rw [card_map]
    exact l.trans (H.edge_le h.1 h.2)
  intro a i
  have r := (graph P H).mem_cutFin.mpr i
  rw [← eq] at r
  obtain ⟨f,_,e⟩ := mem_map.mp r
  exact ⟨f,e.symm⟩

omit [Fintype V] [Fintype E] [Fintype F] in
theorem same_side (t : ∀ a ∈ (graph P H).cut S, ∃ f, a = .inr (x,f)) (p : V × W) :
    p ∈ S ↔ next P p ∈ S := by
  have a (q : V × W) (i : q ∈ S) : next P q ∈ S := by
    by_contra j
    obtain ⟨⟨e,b⟩,rfl⟩ := P.pos.surjective q
    rw [reverse] at j
    obtain ⟨_,h⟩ := t (.inl e) ((outer_mem P H).mpr ⟨b,i,j⟩)
    contradiction
  exact ⟨a p,fun i => (twice P p) ▸ a _ i⟩

omit [Fintype V] [Fintype E] [Fintype F] in
theorem other_layers (c : H.Connected)
    (t : ∀ a ∈ (graph P H).cut S, ∃ f, a = .inr (x,f)) (n : y ≠ x) :
    uniform S y := by
  rw [constant_iff]
  intro i
  obtain ⟨f,j⟩ := H.connected_iff_cut.mp c (layer S y) i.1 i.2
  obtain ⟨_,h⟩ := t _ ((local_mem P H).mpr j)
  exact n (Prod.mk.inj (Sum.inr.inj h)).1

theorem separates (s : ∀ e, ¬G.Loop e) (c : H.Connected) (h : split S x)
    (l : ((graph P H).cutFin S).card ≤ H.edgeConnectivity) : ¬G.Joined {x}ᶜ := by
  intro j
  have t := single_layer P H h l
  have stay := same_side P H t
  have con := fun {y : V} (n : y ≠ x) => other_layers P H c t n
  let R (v : V) := (v,H.vertices.some) ∈ S
  have stable : G.StableOn {x}ᶜ R := by
    intro y i z k a
    obtain ⟨b,d,e⟩ := from_edge P a
    have r := stay (y,b)
    rw [e] at r
    exact (con i _ b).trans (r.trans (con k d _))
  have color (u : W) : R (next P (x,u)).1 ↔ (x,u) ∈ S := by
    exact (con (external P s (x,u)).symm _ (next P (x,u)).2).trans (stay (x,u)).symm
  obtain ⟨⟨u,a⟩,v,b⟩ := h
  exact b ((color v).mp (j R stable _ (external P s (x,u)).symm _
    (external P s (x,v)).symm ((color u).mpr a)))

theorem improved [Nontrivial V] (s : ∀ e, ¬G.Loop e) (c : H.Connected)
    (r : ∀ x : V, G.Joined {x}ᶜ) :
    min G.edgeConnectivity (H.edgeConnectivity+1) ≤ (graph P H).edgeConnectivity := by
  letI := H.vertices
  apply cut_bound.mpr
  intro S i j
  by_cases h : ∃ x, split S x
  · obtain ⟨x,h⟩ := h
    exact (min_le_right _ _).trans (lt_of_not_ge (fun t => separates P H s c h t (r x)))
  exact (min_le_left _ _).trans (exterior_lower P H i j fun x =>
    constant_iff.mpr (fun t => h ⟨x,t⟩))

end Replacement

end
end Xu
