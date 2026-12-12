import XuGraph.Chapter03.FacePins

namespace Xu
open Set Metric unitInterval
noncomputable section

theorem Disks.shrink_all {V : Type*} {P : V ↪ ℂ} (D : Disks P) {K : Set ℂ}
    (c : IsClosed K) (m : ∀ v, P v ∉ K) : ∃ A : Disks P,
      (∀ v, A.r v ≤ D.r v) ∧ ∀ v, Disjoint K (closedBall (P v) (A.r v)) := by
  choose r p a using fun v => Disks.avoid_set (P v) K c (m v)
  let d v := min (D.r v) (r v)
  have l (v : V) : d v ≤ D.r v := min_le_left _ _
  exact ⟨⟨d,fun v => lt_min (D.pos v) (p v),fun v w n => (D.separate v w n).mono
    (closedBall_subset_closedBall (l v)) (closedBall_subset_closedBall (l w))⟩,
    l,fun v => (a v).mono_right (closedBall_subset_closedBall (min_le_right _ _))⟩

namespace UGraph.Representation
variable {V E : Type*} {G : UGraph V E} (R : G.PlaneGraph) [Finite V] [Finite E]

theorem adjusted_away (l : ∀ e, ¬G.Loop e) {D : Disks R.point} (h : R.Protected D)
    {K : Set ℂ} (c : IsClosed K) (m : K ⊆ R.carrierᶜ) :
    ∃ T : G.PlaneGraph, T.Accessible ∧ R.Adjusted T D ∧ K ⊆ T.carrierᶜ := by
  obtain ⟨A,u,b⟩ := D.shrink_all c (fun v a => m a (R.vertex_mem v))
  have ne := R.end_ne l
  obtain ⟨T,f,p,a⟩ := A.realize_access R.first R.last (fun e => range (R.curve e))
    R.endpoints ne (fun e => ⟨_,mem_closedBall_self (A.pos _).le,_,mem_closedBall_self (A.pos _).le,
      .inr ⟨R.curve e,R.curve_inj (ne e),Subset.rfl⟩⟩)
    (fun e v g q => (h.other e v g q).mono_right (closedBall_subset_closedBall (u v)))
    (fun _ _ _ r => R.free_unique A r)
  refine ⟨T,?_,h.adjusted u f p,?_⟩
  · intro x
    rw [f]
    exact (RadialAccess.finite (finite_range T.point)).union
      (RadialAccess.all _ (fun e => a e x))
  rintro z i (v|r)
  · rw [f] at v
    exact m i (.inl v)
  obtain ⟨e,q⟩ := mem_iUnion.mp r
  rcases p e q with ⟨o,_⟩|⟨v,_,_,_,_,d⟩
  · exact m i (.inr (mem_iUnion.mpr ⟨e,o⟩))
  exact disjoint_left.mp (b v) i (ball_subset_closedBall d)

theorem pin_compact (l : ∀ e, ¬G.Loop e) {D : Disks R.point} (h : R.Protected D)
    (U : R.Face) (x : {v // R.touches U v}) :
    ∃ K : Set ℂ, IsCompact K ∧ IsPreconnected K ∧ U.anchor ∈ K ∧ K ⊆ U.points ∧
      ∀ T : G.PlaneGraph, R.Adjusted T D → ∀ W : T.Face, K ⊆ W.points → T.touches W x.val := by
  obtain ⟨z,a,b⟩ := h.vertex_pin l x.property
  rcases ArcJoin.inside U.connected.isPreconnected (U.isOpen R.compact.isClosed) U.anchor_mem a with
    rfl|⟨p,_,k⟩
  · exact ⟨{U.anchor},isCompact_singleton,isPreconnected_singleton,mem_singleton _,
      singleton_subset_iff.mpr a,fun T d W m => b T d W (m rfl)⟩
  exact ⟨range p,isCompact_range p.continuous,isPreconnected_range p.continuous,
    p.source_mem_range,k,fun T d W m => b T d W (m p.target_mem_range)⟩

def Retains (R T : G.PlaneGraph) :=
  T.point = R.point ∧ ∀ U : R.Face, ∃ W : T.Face, ∀ x, R.touches U x → T.touches W x

theorem prepare_faces_loopless (l : ∀ e, ¬G.Loop e) :
    ∃ T : G.PlaneGraph, T.Accessible ∧ R.Retains T := by
  letI := R.faces_finite
  obtain ⟨D,h⟩ := R.protected_disks
  choose K c p a u b using R.pin_compact l h
  let L (U : R.Face) := insert U.anchor (⋃ x, K U x)
  have cl (U : R.Face) : IsCompact (L U) := (isCompact_iUnion (c U)).insert _
  have su : (⋃ U, L U) ⊆ R.carrierᶜ := by
    intro z m
    obtain ⟨U,w⟩ := mem_iUnion.mp m
    apply U.outside
    rcases w with e|q
    · exact e.symm ▸ U.anchor_mem
    obtain ⟨x,k⟩ := mem_iUnion.mp q
    exact u U x k
  obtain ⟨T,t,g,f⟩ := R.adjusted_away l h (isCompact_iUnion cl).isClosed su
  refine ⟨T,t,g.1,fun U => ?_⟩
  have n : U.anchor ∉ T.carrier := f (mem_iUnion.mpr ⟨U,mem_insert _ _⟩)
  refine ⟨Region.atPoint n,fun x m => b U ⟨x,m⟩ T g _ ?_⟩
  exact Region.maximal _ (p U ⟨x,m⟩)
    (fun _ z => f (mem_iUnion.mpr ⟨U,.inr (mem_iUnion.mpr ⟨⟨x,m⟩,z⟩)⟩))
    (a U ⟨x,m⟩) (Region.contains _)

theorem prepare_faces : ∃ T : G.PlaneGraph, T.Accessible ∧ R.Retains T := by
  obtain ⟨T,t,d,k⟩ := (R.divided univ).prepare_faces_loopless
    (G.divided_loopless _ (fun _ _ => trivial))
  refine ⟨T.folded,fun x => (t (.inl x)).mono T.folded_sub,?_,fun U => ?_⟩
  · exact Function.Embedding.ext fun x => congrArg (fun g => g (Sum.inl x)) d
  obtain ⟨W,b⟩ := k (U.parent (R.divided_sub univ))
  refine ⟨W.parent T.folded_sub,fun x h => ?_⟩
  exact closure_mono (W.subset_parent T.folded_sub)
    (b (.inl x) (closure_mono (U.subset_parent (R.divided_sub univ)) h))

end UGraph.Representation
end
end Xu
