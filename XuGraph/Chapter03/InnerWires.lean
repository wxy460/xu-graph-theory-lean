import XuGraph.Chapter03.DualDrawing

namespace Xu
open Set unitInterval

theorem Region.segment_inside {K : Set ℂ} (U : Region K) {x y : ℂ} (n : x ∈ K)
    (h : y ∈ U.points) (l : ∀ z ∈ segment ℝ x y, z ∈ K → z = x)
    {z : ℂ} (m : z ∈ segment ℝ x y) (d : z ≠ x) : z ∈ U.points := by
  have a : x ≠ y := fun e => U.outside h (e ▸ n)
  let p := Path.segment x y
  have i : Function.Injective p := fun _ _ e => Subtype.ext (AffineMap.lineMap_injective ℝ a e)
  have s : p '' Ioc (0 : I) 1 ⊆ Kᶜ := by
    rintro _ ⟨t,b,rfl⟩ k
    exact b.1.ne' (i ((l _ ((Path.range_segment x y).subset (mem_range_self t)) k).trans p.source.symm))
  obtain ⟨t,rfl⟩ := (Path.range_segment x y).symm.subset m
  exact U.maximal (isPreconnected_Ioc.image _ p.continuous.continuousOn) s
    ⟨1,right_mem_Ioc.mpr zero_lt_one,p.target⟩ h
    ⟨t,⟨lt_of_le_of_ne (show (0 : I) ≤ t from t.property.1) (fun e => d ((congrArg p e.symm).trans p.source)),t.property.2⟩,rfl⟩

namespace UGraph.Representation
variable {V E : Type*} {G : UGraph V E} {R : G.PlaneGraph}
    {x y : V} [Finite V] [Finite E]

theorem local_touch {K : Set ℂ} (s : K ⊆ R.carrier)
    {U : Region K} {W : R.Face} (j : W.points ⊆ U.points)
    (t : R.point x ∈ closure U.points)
    (b : ∀ z ∈ R.carrier, z ∈ U.points → z = R.point x ∨ ∃ e, G.Inc e x ∧ z ∈ R.openArc e) :
    R.touches W x := by
  let L := R.carrier ∩ U.pointsᶜ
  have a : K ⊆ L := fun _ h => ⟨s h,fun m => U.outside m h⟩
  obtain ⟨A,r⟩ := U.fresh a (fun _ h p => p.2 h)
  refine R.touches_subface (U := A) (by rw [r];exact j) (by rw [r];exact t) ?_
  exact fun z m n => b z m (by_contra fun h => n ⟨m,h⟩)

theorem Accessible.inner_wire (a : R.Accessible) (ne : x ≠ y) (U : R.Face)
    (u : R.touches U x) (v : R.touches U y) :
    ∃ p : Path (R.point x) (R.point y), Function.Injective p ∧
      (∀ t ∈ Ioo (0 : I) 1, p t ∈ U.points) ∧ ∀ z, RadialAccess (range p) (R.point z) := by
  have o := U.isOpen R.compact.isClosed
  obtain ⟨b,h,l⟩ := (a x).access o u
  obtain ⟨c,k,r⟩ := (a y).access o v
  obtain ⟨M,m,j,t⟩ : ∃ M : Set ℂ, IsCompact M ∧ M ⊆ U.points ∧ ArcJoin M b c := by
    rcases ArcJoin.inside U.connected.isPreconnected o h k with e|⟨p,i,d⟩
    · subst c
      exact ⟨{b},isCompact_singleton,singleton_subset_iff.mpr h,.inl rfl⟩
    exact ⟨range p,isCompact_range p.continuous,d,.inr ⟨p,i,Subset.rfl⟩⟩
  let A := segment ℝ (R.point x) b ∪ M ∪ segment ℝ (R.point y) c
  have left : ArcJoin A (R.point x) b := ArcJoin.line (subset_union_left.trans subset_union_left)
  have right : ArcJoin A (R.point y) c := ArcJoin.line subset_union_right
  have mid : ArcJoin A b c := t.mono (subset_union_right.trans subset_union_left)
  obtain ⟨p,i,s⟩ := ((left.trans mid).trans right.symm).take (R.point.injective.ne ne)
  refine ⟨p,i,?_,fun z => ?_⟩
  · intro d n
    rcases s (mem_range_self d) with (g|g)|g
    · exact U.segment_inside (R.vertex_mem x) h l g (fun e => n.1.ne' (i (e.trans p.source.symm)))
    · exact j g
    exact U.segment_inside (R.vertex_mem y) k r g (fun e => n.2.ne (i (e.trans p.target.symm)))
  have w : RadialAccess M (R.point z) :=
    RadialAccess.of_closed m.isClosed (fun e => U.outside (j e) (R.vertex_mem z))
  exact (((RadialAccess.line _ _ _).union w).union (RadialAccess.line _ _ _)).mono s

end UGraph.Representation
end Xu
