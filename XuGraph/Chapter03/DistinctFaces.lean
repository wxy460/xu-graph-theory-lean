import XuGraph.Chapter03.ArcNeighborhood

namespace Xu.UGraph.Representation
open Set Metric PlaneLog
noncomputable section
variable {V E : Type*} {G : UGraph V E} (R : G.PlaneGraph) [Finite V] [Finite E]

theorem index_disks (l : ∀ e, ¬G.Loop e) :
    ∃ D : Disks R.point, R.Protected D ∧
      ∀ T : G.PlaneGraph, R.Adjusted T D → ∀ U : R.Face, ∀ e,
        HasLog (range (R.curve e) ∪ range (T.curve e)) (puncture U.anchor) := by
  letI := R.faces_finite
  have arc (e : E) (U : R.Face) : U.anchor ∉ range (R.curve e) :=
    fun h => U.anchor_out (.inr (mem_iUnion.mpr ⟨e,h⟩))
  choose O o s b using fun (e : E) (U : R.Face) =>
    arc_neighborhood (R.curve e).continuous (R.curve_inj (R.end_ne l e)) (arc e U)
  let A (v : V) := ⋂ i : {e // G.Inc e v}, ⋂ U, O i.val U
  have j (v) : IsOpen (A v) :=
    isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite (o i.val)
  have inside (v) : R.point v ∈ A v := by
    apply mem_iInter.mpr
    intro i
    apply mem_iInter.mpr
    intro U
    apply s
    have w := i.property
    rw [Inc,← R.endpoints,Sym2.mem_iff] at w
    rcases w with t|t
    · exact (congrArg R.point t).symm ▸ (R.curve i.val).source_mem_range
    exact (congrArg R.point t).symm ▸ (R.curve i.val).target_mem_range
  obtain ⟨D,h⟩ := R.protected_disks
  obtain ⟨B,g⟩ := Disks.avoiding R.point (fun v => (A v)ᶜ)
    (fun v => (j v).isClosed_compl) (fun v n => n (inside v))
  let d v := min (D.r v) (B.r v)
  have a (v) : d v ≤ D.r v := min_le_left _ _
  let F : Disks R.point := ⟨d,fun v => lt_min (D.pos v) (B.pos v),
    fun v w n => (D.separate v w n).mono (closedBall_subset_closedBall (a v))
      (closedBall_subset_closedBall (a w))⟩
  refine ⟨F,⟨fun e v n => (h.front e v n).mono_right (closedBall_subset_closedBall (a v)),
    fun e v n => (h.back e v n).mono_right (closedBall_subset_closedBall (a v))⟩,?_⟩
  intro T k U e
  refine (b e U).smaller (union_subset (s e U) ?_)
  intro z m
  rcases k.edge m with p|⟨v,i,t⟩
  · exact s _ _ p
  have y : z ∈ A v := by
    by_contra n
    exact disjoint_left.mp (g v) n (closedBall_subset_closedBall (min_le_right _ _) t)
  exact mem_iInter.mp (mem_iInter.mp y ⟨e,i⟩) U

theorem prepare_distinct (l : ∀ e, ¬G.Loop e) :
    ∃ T : G.PlaneGraph, T.Accessible ∧ T.point = R.point ∧
      ∃ f : R.Face ↪ T.Face, ∀ U x, R.touches U x → T.touches (f U) x := by
  letI := R.faces_finite
  obtain ⟨D,h,r⟩ := R.index_disks l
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
  obtain ⟨T,t,g,w⟩ := R.adjusted_away l h (isCompact_iUnion cl).isClosed su
  have n (U : R.Face) : U.anchor ∉ T.carrier := w (mem_iUnion.mpr ⟨U,mem_insert _ _⟩)
  let f (U : R.Face) := Region.atPoint (n U)
  have inj : Function.Injective f := by
    intro U W e
    have q : W.anchor ∈ (f U).points := by rw [e];exact Region.contains _
    have z := same_region T.compact.isClosed (f U) (Region.contains _) q
    have m := R.log_transfer T g.1 z (fun i => (r T g U i).div (r T g W i))
    exact U.eq_of_mem W ((ratio_iff R.compact U U.anchor_mem W.anchor_out).mp m) W.anchor_mem
  refine ⟨T,t,g.1,⟨f,inj⟩,?_⟩
  intro U x m
  apply b U ⟨x,m⟩ T g (f U)
  exact Region.maximal (f U) (p U ⟨x,m⟩)
    (fun _ z => w (mem_iUnion.mpr ⟨U,.inr (mem_iUnion.mpr ⟨⟨x,m⟩,z⟩)⟩))
    (a U ⟨x,m⟩) (Region.contains (n U))

end
end Xu.UGraph.Representation
