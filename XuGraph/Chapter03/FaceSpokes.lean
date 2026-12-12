import XuGraph.Chapter03.DistinctFaces
import XuGraph.Chapter03.StarExtension

namespace Xu
open Set unitInterval

theorem Region.fresh {K L : Set ℂ} (U : Region K) (s : K ⊆ L) (k : U.points ⊆ Lᶜ) :
    ∃ W : Region L, W.points = U.points := by
  let W := Region.atPoint (k U.anchor_mem)
  exact ⟨W,W.unchanged s k (W.parent_eq s (Region.contains _) U.anchor_mem)⟩

theorem Region.fresh_touch {K L : Set ℂ} (U : Region K) (s : K ⊆ L)
    {W : Region L} {z : ℂ} (n : z ∈ U.points) (w : z ∈ closure W.points)
    (c : IsClosed K) : W.points ⊆ U.points := by
  have j := W.subset_parent s
  have i := (W.parent s).closure_out c (closure_mono j w) (U.outside n)
  rwa [← U.eq_of_mem _ n i] at j

namespace UGraph.Representation
variable {V E : Type*} {G : UGraph V E} {R : G.PlaneGraph}
    {x y : V} [Finite V] [Finite E]

theorem add_spoke (a : R.Accessible) (n : x ≠ y) (h : R.share x y)
    {K : Set ℂ} (c : IsClosed K) (k : K ⊆ R.carrier)
    {U : Region K} (m : R.point x ∈ U.points) :
    ∃ T : (G.addEdge x y).PlaneGraph, T.Accessible ∧ T.point = R.point ∧
      R.carrier ⊆ T.carrier ∧ T.carrier ⊆ R.carrier ∪ U.points ∧
      (∀ z, R.share x z → T.share x z) ∧
      ∀ v z, (∃ W : Region K, W ≠ U ∧ R.point v ∈ W.points) → R.share v z → T.share v z := by
  obtain ⟨W,d,b⟩ := h
  obtain ⟨p,i,r,w⟩ := a.wire n W d b
  let T := R.insertPath p r (fun _ _ _ => @i _ _)
  have s : R.carrier ⊆ T.carrier := by
    rintro z (⟨v,rfl⟩|l)
    · exact T.vertex_mem _
    obtain ⟨e,t,rfl⟩ := mem_iUnion.mp l
    exact T.edge_mem (some e) t
  have j : T.carrier ⊆ R.carrier ∪ T.openArc none := by
    rintro z (⟨v,rfl⟩|l)
    · exact .inl (R.vertex_mem _)
    obtain ⟨e,t,rfl⟩ := mem_iUnion.mp l
    cases e with
    | some e => exact .inl (R.edge_mem e t)
    | none =>
      rcases split_time t with rfl|rfl|l
      · exact .inl (p.source.symm ▸ R.vertex_mem x)
      · exact .inl (p.target.symm ▸ R.vertex_mem y)
      exact .inr ⟨t,l,rfl⟩
  have t : T.Accessible := fun v =>
    ((a v).union (w v)).mono (j.trans (union_subset_union_right _ (image_subset_range _ _)))
  have z : T.openArc none ⊆ U.points := by
    have free : T.openArc none ⊆ Kᶜ := by
      rintro _ ⟨q,f,rfl⟩ l
      exact r _ f (k l)
    let A := Region.atPoint (free (T.arc_nonempty none).choose_spec)
    have l := A.maximal (isPreconnected_Ioo.image _ p.continuous.continuousOn) free
      (T.arc_nonempty none).choose_spec (Region.contains (free (T.arc_nonempty none).choose_spec))
    have v : closure (Ioo (0 : I) 1) ⊆ p ⁻¹' closure A.points :=
      closure_minimal (fun u q => subset_closure (l ⟨u,q,rfl⟩))
        (isClosed_closure.preimage p.continuous)
    rw [closure_Ioo zero_lt_one.ne] at v
    have q : p 0 ∈ closure A.points := v (left_mem_Icc.mpr zero_le_one)
    rw [p.source] at q
    rwa [← U.eq_of_mem _ m (A.closure_out c q (U.outside m))] at l
  have g := j.trans (union_subset_union_right _ z)
  refine ⟨T,t,rfl,s,g,?_,?_⟩
  · rintro v ⟨D,u,v⟩
    exact T.share_subface R.compact.isClosed s (U := D) u v
      (fun _ f l => .inr ⟨none,Sym2.mem_mk_left _ _,(j f).resolve_left l⟩)
  rintro v u ⟨D,q,i⟩ ⟨Y,l,f⟩
  have incl := D.fresh_touch k i l c
  obtain ⟨Z,e⟩ := Y.fresh s (fun _ b p => q (D.eq_of_mem U (incl b)
    ((g p).resolve_left (Y.outside b))))
  exact ⟨Z,closure_mono e.symm.subset l,closure_mono e.symm.subset f⟩

end UGraph.Representation
end Xu
