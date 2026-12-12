import XuGraph.Chapter03.DualTable

namespace Xu.UGraph.Representation
open Set unitInterval Pieces
open scoped Classical
noncomputable section
variable {V E A F : Type*} {G : UGraph V E} {H : UGraph A F} {J : Set E}
  (T : (G.subdivide J).PlaneGraph)

theorem fold_piece (i : Pieces J) : T.openArc i ⊆ T.folded.openArc (original i) := by
  rintro _ ⟨t,m,rfl⟩
  have h : T.curve i t ∈ range (T.alongParts.curve i) := by
    refine ⟨T.direction i (G.partStart J i) t,?_⟩
    change T.directed i _ _ (show s(G.partStart J i,G.partFinish J i) =
      (G.subdivide J).ends i from rfl) _ = _
    rw [T.directed_apply]
    by_cases k : T.first i = G.partStart J i <;> simp [direction,k]
  have r : T.curve i t ∈ range (T.folded.curve (original i)) := by
    change _ ∈ range (T.foldPath _)
    rcases i with i|⟨i,_|_⟩
    · rw [original,foldPath,dif_neg i.property];exact h
    · rw [original,foldPath,dif_pos i.property]
      erw [Path.trans_range (T.alongParts.curve (.inr (i,false))) (T.alongParts.curve (.inr (i,true)))]
      exact .inl h
    rw [original,foldPath,dif_pos i.property]
    erw [Path.trans_range (T.alongParts.curve (.inr (i,false))) (T.alongParts.curve (.inr (i,true)))]
    exact .inr h
  obtain ⟨u,k⟩ := r
  rcases split_time u with rfl|rfl|a
  · exact (T.avoids i t m _ (k.symm.trans (T.folded.curve _).source)).elim
  · exact (T.avoids i t m _ (k.symm.trans (T.folded.curve _).target)).elim
  exact ⟨u,a,k⟩

variable (Q : H.PlaneGraph) {φ : V ⊕ ↥J ↪ A} {j : Pieces J ↪ F}
    (k : (G.subdivide J).Preserves H φ j)

theorem fold_in : (Q.pull k).folded.carrier ⊆ Q.carrier := by
  refine (Q.pull k).folded_sub.trans ?_
  rintro _ (⟨x,rfl⟩|u)
  · exact Q.vertex_mem _
  obtain ⟨i,t,rfl⟩ := mem_iUnion.mp u
  exact Q.edge_mem (j i) t

theorem fold_misses {d : F} (n : ∀ i, j i ≠ d) :
    Q.openArc d ⊆ (Q.pull k).folded.carrierᶜ := by
  rintro z ⟨t,l,rfl⟩ m
  rcases (Q.pull k).folded_sub m with ⟨x,h⟩|m
  · exact Q.avoids _ _ l _ h.symm
  obtain ⟨i,u,h⟩ := mem_iUnion.mp m
  exact n i (Q.unique _ _ l (j i) u h.symm).1.symm

theorem fold_shows (i : Pieces J) {U : Q.Face} (h : j i ∈ Q.boundary U) :
    original i ∈ (Q.pull k).folded.boundary (U.parent (Q.fold_in k)) := by
  obtain ⟨t,l,y⟩ := h
  obtain ⟨b,w,z⟩ := (Q.pull k).fold_piece i (show Q.curve (j i) t ∈ (Q.pull k).openArc i
    from ⟨t,l,rfl⟩)
  refine ⟨b,w,?_,fun v => (U.parent (Q.fold_in k)).outside (interior_subset v)
    ((Q.pull k).folded.edge_mem _ _)⟩
  rw [z]
  exact closure_mono (U.subset_parent _) y.1

variable [Finite V] [Finite E] [Finite A] [Finite F]

theorem parent_merge {D : G.PlaneGraph} (s : D.carrier ⊆ Q.carrier)
    {d : F} (k : Q.openArc d ⊆ D.carrierᶜ) {U W : Q.Face}
    (h : d ∈ Q.boundary U) (l : d ∈ Q.boundary W) : U.parent s = W.parent s := by
  have p (Y : Q.Face) (b : d ∈ Q.boundary Y) : Q.curve d mid ∈ (Y.parent s).points :=
    (Y.parent s).closure_out D.compact.isClosed (closure_mono (Y.subset_parent _)
      (Q.open_arc_closure b mid_inside)) (k ⟨_,mid_inside,rfl⟩)
  exact (U.parent s).eq_of_mem _ (p U h) (p W l)

theorem parent_onto {D : G.PlaneGraph} (s : D.carrier ⊆ Q.carrier) :
    Function.Surjective (fun U : Q.Face => U.parent s) := by
  intro Y
  obtain ⟨U,h,_⟩ := Q.child_closure D.compact.isClosed s Y (subset_closure Y.anchor_mem)
  exact ⟨U,U.parent_eq s U.anchor_mem (h U.anchor_mem)⟩

end
end Xu.UGraph.Representation
