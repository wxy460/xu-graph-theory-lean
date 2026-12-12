import XuGraph.Chapter03.TriangularFaces

namespace Xu
open Set unitInterval
noncomputable section

namespace Region

theorem across_closed {K A B : Set ℂ} [Finite (Region K)]
    (ca : IsClosed A) (cb : IsClosed B) (cover : K = A ∪ B)
    (na : A.Nonempty) (nb : B.Nonempty) (sep : Disjoint A B) :
    ∃ U : Region K, (closure U.points ∩ A).Nonempty ∧ (closure U.points ∩ B).Nonempty := by
  let S := {U : Region K | (closure U.points ∩ A).Nonempty}
  let L (T : Set (Region K)) := ⋃ U ∈ T, closure U.points
  have cl (T : Set (Region K)) : IsClosed (L T) :=
    (Set.toFinite T).isClosed_biUnion fun _ _ => isClosed_closure
  have cov : univ ⊆ (A ∪ L S) ∪ (B ∪ L Sᶜ) := by
    intro z _
    by_cases h : z ∈ K
    · rw [cover] at h
      exact h.elim (fun t => .inl (.inl t)) (fun t => .inr (.inl t))
    let U := atPoint h
    have k : z ∈ closure U.points := subset_closure (contains h)
    by_cases m : U ∈ S
    · exact .inl (.inr (mem_iUnion₂.mpr ⟨U,m,k⟩))
    exact .inr (.inr (mem_iUnion₂.mpr ⟨U,m,k⟩))
  obtain ⟨x,_,a,b⟩ := isPreconnected_closed_iff.mp isPreconnected_univ _ _ (ca.union (cl S))
    (cb.union (cl Sᶜ)) cov
    (by rw [univ_inter];exact na.mono subset_union_left)
    (by rw [univ_inter];exact nb.mono subset_union_left)
  have no : x ∉ A := by
    intro t
    obtain ⟨W,u,v⟩ := mem_iUnion₂.mp (b.resolve_left (disjoint_left.mp sep t))
    exact u (show W ∈ S from ⟨x,v,t⟩)
  obtain ⟨U,m,n⟩ := mem_iUnion₂.mp (a.resolve_left no)
  refine ⟨U,m,x,n,?_⟩
  by_contra q
  obtain ⟨W,u,v⟩ := mem_iUnion₂.mp (b.resolve_left q)
  have k : x ∉ K := by rw [cover];exact fun h => h.elim no q
  have c : IsClosed K := cover.symm ▸ ca.union cb
  have eq := U.eq_of_mem W (U.closure_out c n k) (W.closure_out c v k)
  exact u (eq ▸ m)

end Region

namespace UGraph.Representation
variable {V E : Type*} {G : UGraph V E} (R : G.PlaneGraph) (S : Set V)

def traceOn := R.point '' S ∪ ⋃ e ∈ {e | R.first e ∈ S}, range (R.curve e)

theorem trace_point {x : V} (h : x ∈ S) : R.point x ∈ R.traceOn S := .inl ⟨x,h,rfl⟩

theorem trace_nonempty (h : S.Nonempty) : (R.traceOn S).Nonempty :=
  (h.image _).mono subset_union_left

theorem trace_closed [Finite V] [Finite E] : IsClosed (R.traceOn S) :=
  ((Set.toFinite S).image _).isClosed.union
    ((Set.toFinite _).isClosed_biUnion fun _ _ => (isCompact_range (R.curve _).continuous).isClosed)

theorem trace_cover : R.carrier = R.traceOn S ∪ R.traceOn Sᶜ := by
  have sub (T : Set V) : R.traceOn T ⊆ R.carrier := by
    rintro z (⟨v,_,rfl⟩|h)
    · exact R.vertex_mem v
    obtain ⟨e,_,t,rfl⟩ := mem_iUnion₂.mp h
    exact R.edge_mem _ _
  apply Subset.antisymm _ (union_subset (sub _) (sub _))
  rintro z (⟨v,rfl⟩|h)
  · by_cases m : v ∈ S
    · exact .inl (R.trace_point _ m)
    exact .inr (R.trace_point _ m)
  obtain ⟨e,t,rfl⟩ := mem_iUnion.mp h
  by_cases m : R.first e ∈ S
  · exact .inl (.inr (mem_iUnion₂.mpr ⟨e,m,mem_range_self t⟩))
  exact .inr (.inr (mem_iUnion₂.mpr ⟨e,m,mem_range_self t⟩))

theorem trace_cases (stable : ∀ e, R.first e ∈ S ↔ R.last e ∈ S) {z : ℂ}
    (h : z ∈ R.traceOn S) :
    (∃ x ∈ S, R.point x = z) ∨ ∃ e, R.first e ∈ S ∧ z ∈ R.openArc e := by
  rcases h with m|h
  · exact .inl m
  obtain ⟨e,k,t,rfl⟩ := mem_iUnion₂.mp h
  rcases split_time t with rfl|rfl|a
  · exact .inl ⟨_,k,(R.curve e).source.symm⟩
  · exact .inl ⟨_,(stable e).mp k,(R.curve e).target.symm⟩
  exact .inr ⟨e,k,t,a,rfl⟩

theorem trace_separate (stable : ∀ e, R.first e ∈ S ↔ R.last e ∈ S) :
    Disjoint (R.traceOn S) (R.traceOn Sᶜ) := by
  apply disjoint_left.mpr
  intro z m n
  rcases R.trace_cases _ stable m with ⟨x,v,rfl⟩|⟨e,v,t,h,rfl⟩ <;>
    rcases R.trace_cases _ (fun i => not_congr (stable i)) n with ⟨y,w,k⟩|⟨b,w,u,l,k⟩
  · exact w (R.point.injective k ▸ v)
  · exact R.avoids _ _ l _ k
  · exact R.avoids _ _ h _ k.symm
  · exact w ((R.unique _ _ h _ _ k.symm).1 ▸ v)

variable [Finite V] [Finite E]

theorem trace_touches (stable : ∀ e, R.first e ∈ S ↔ R.last e ∈ S)
    (U : R.Face) (p : (closure U.points ∩ R.traceOn S).Nonempty) :
    ∃ x ∈ S, R.touches U x := by
  obtain ⟨z,m,n⟩ := p
  rcases R.trace_cases _ stable n with ⟨x,v,rfl⟩|⟨e,v,t,h,rfl⟩
  · exact ⟨x,v,m⟩
  have b : e ∈ R.boundary U :=
    ⟨t,h,m,fun a => U.outside (interior_subset a) (R.edge_mem e t)⟩
  exact ⟨_,v,(R.touches_ends b).1⟩

theorem cross_face (a : S.Nonempty) (b : Sᶜ.Nonempty) (h : ¬(G.cut S).Nonempty) :
    ∃ U : R.Face, ∃ x ∈ S, ∃ y ∈ Sᶜ, R.touches U x ∧ R.touches U y := by
  letI := R.faces_finite
  have stable : ∀ e, R.first e ∈ S ↔ R.last e ∈ S :=
    fun e => by_contra fun n => h ⟨e,(G.sides (R.endpoints _).symm).mpr n⟩
  obtain ⟨U,x,y⟩ := Region.across_closed (R.trace_closed S) (R.trace_closed Sᶜ)
    (R.trace_cover S) (R.trace_nonempty _ a) (R.trace_nonempty _ b) (R.trace_separate S stable)
  obtain ⟨i,u,v⟩ := R.trace_touches _ stable U x
  obtain ⟨j,w,t⟩ := R.trace_touches Sᶜ (fun e => not_congr (stable e)) U y
  exact ⟨U,i,u,j,w,v,t⟩

include R in
theorem maximal_connected (s : G.MaximalPlanar) : G.Connected := by
  apply G.connected_iff_cut.mpr
  intro T a b
  by_contra empty
  obtain ⟨U,x,m,y,n,i,j⟩ := R.cross_face T a b empty
  obtain ⟨e,h⟩ := R.maximal_clique s U i j (fun t => n (t ▸ m))
  exact empty ⟨e,x,m,y,n,h⟩

end UGraph.Representation
end
end Xu
