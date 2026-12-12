import XuGraph.Chapter03.RoutedDual

namespace Xu.UGraph.Representation
open Set unitInterval
open scoped Classical
noncomputable section
variable {V E : Type*} {G : UGraph V E} (S : (G.subdivide univ).PlaneGraph)

theorem half_in_fold (e : E) (b : Bool) :
    range (S.curve (half e b)) ⊆ range (S.folded.curve e) := by
  rintro _ ⟨t,rfl⟩
  change _ ∈ range (S.foldPath e)
  rw [foldPath,dif_pos (mem_univ e)]
  erw [Path.trans_range (S.alongParts.curve (half e false)) (S.alongParts.curve (half e true))]
  let i := half e b
  have h : S.curve i t ∈ range (S.alongParts.curve i) := by
    refine ⟨S.direction i (G.partStart univ i) t,?_⟩
    change S.directed i _ _ (show s(G.partStart univ i,G.partFinish univ i) =
      (G.subdivide univ).ends i from rfl) _ = _
    rw [S.directed_apply]
    by_cases k : S.first i = G.partStart univ i <;> simp [direction,k]
  cases b
  · exact .inl h
  exact .inr h

theorem mark_in_fold (e : E) : S.point (mark V e) ∈ S.folded.openArc e := by
  have h : S.point (mark V e) ∈ range (S.curve (half e false)) :=
    S.incident_point (by rw [Inc,G.half_ends];simp)
  obtain ⟨t,w⟩ := S.half_in_fold e false h
  rcases split_time t with rfl|rfl|i
  · exact (Sum.inr_ne_inl (S.point.injective (w.symm.trans (S.folded.curve e).source))).elim
  · exact (Sum.inr_ne_inl (S.point.injective (w.symm.trans (S.folded.curve e).target))).elim
  exact ⟨t,i,w⟩

theorem fold_boundary [Finite V] [Finite E] {Y : S.folded.Face} {e : E}
    (m : e ∈ S.folded.boundary Y) (b : Bool) : S.openArc (half e b) ⊆ closure Y.points := by
  rintro _ ⟨t,_,rfl⟩
  obtain ⟨u,h⟩ := S.half_in_fold e b (mem_range_self t)
  exact h ▸ (S.folded.entire_boundary m u).1

theorem inc_closure {A F : Type*} {H : UGraph A F} (D : H.PlaneGraph)
    {i : F} {x : A} {U : Set ℂ} (h : D.openArc i ⊆ U) (a : H.Inc i x) :
    D.point x ∈ closure U := by
  have b : closure (Ioo (0 : I) 1) ⊆ (D.curve i) ⁻¹' closure U :=
    closure_minimal (fun t j => subset_closure (h ⟨t,j,rfl⟩))
      (isClosed_closure.preimage (D.curve i).continuous)
  rw [closure_Ioo zero_lt_one.ne] at b
  obtain ⟨t,r⟩ := D.incident_point a
  exact r ▸ (show D.curve i t ∈ closure U from b (show t ∈ Icc (0 : I) 1 from ⟨bot_le,le_top⟩))

theorem region_of_arc {A F : Type*} {H : UGraph A F} (D : H.PlaneGraph)
    {i : F} {x : A} {K : Set ℂ} (h : D.openArc i ⊆ Kᶜ) (a : H.Inc i x)
    (c : IsClosed K) {Y : Region K} (m : D.point x ∈ Y.points) : D.openArc i ⊆ Y.points := by
  let W := Region.atPoint (h (D.arc_nonempty i).choose_spec)
  have b := W.maximal (isPreconnected_Ioo.image _ (D.curve i).continuous.continuousOn)
    h (D.arc_nonempty i).choose_spec (Region.contains _)
  rwa [W.eq_of_mem Y (W.closure_out c (D.inc_closure b a) (Y.outside m)) m] at b

end
end Xu.UGraph.Representation
