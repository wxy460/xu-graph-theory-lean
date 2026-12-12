import XuGraph.Chapter03.ArcCuts

namespace Xu.UGraph.Representation
open Set PlaneLog unitInterval
open Complex (exp)
noncomputable section

variable {V E : Type*} {G : UGraph V E} (R : G.PlaneGraph) (e : E) (a b : I)

def middle := R.curve e '' Icc a b

def others := range R.point ∪ ⋃ i : {f : E // f ≠ e}, range (R.curve i.val)

def remainder := R.others e ∪ R.curve e '' (Iic a ∪ Ici b)

theorem others_compact [Finite V] [Finite E] : IsCompact (R.others e) :=
  (finite_range R.point).isCompact.union (isCompact_iUnion fun _ =>
    isCompact_range (R.curve _).continuous)

theorem middle_compact : IsCompact (R.middle e a b) :=
  isCompact_Icc.image (R.curve e).continuous

theorem remainder_compact [Finite V] [Finite E] : IsCompact (R.remainder e a b) :=
  (R.others_compact e).union
    ((isClosed_Iic.union isClosed_Ici).isCompact.image (R.curve e).continuous)

theorem in_others {f : E} (ne : f ≠ e) (t : I) : R.curve f t ∈ R.others e :=
  .inr (mem_iUnion.mpr ⟨⟨f,ne⟩,mem_range_self t⟩)

theorem others_sub : R.others e ⊆ R.carrier := by
  rintro z (h|q)
  · exact .inl h
  obtain ⟨f,t,rfl⟩ := mem_iUnion.mp q
  exact R.edge_mem _ _

theorem not_others {t : I} (i : t ∈ Ioo (0 : I) 1) : R.curve e t ∉ R.others e := by
  rintro (⟨v,k⟩|q)
  · exact R.avoids _ _ i v k.symm
  obtain ⟨f,u,h⟩ := mem_iUnion.mp q
  exact f.property (R.unique _ _ i _ _ h.symm).1.symm

theorem split_cover : R.middle e a b ∪ R.remainder e a b = R.carrier := by
  ext z
  constructor
  · rintro (⟨t,_,rfl⟩|h|⟨t,_,rfl⟩)
    · exact R.edge_mem _ _
    · exact R.others_sub _ h
    exact R.edge_mem _ _
  rintro (m|q)
  · exact .inr (.inl (.inl m))
  obtain ⟨f,t,rfl⟩ := mem_iUnion.mp q
  by_cases h : f = e
  · subst f
    by_cases l : t ∈ Icc a b
    · exact .inl ⟨t,l,rfl⟩
    exact .inr (.inr ⟨t,by simp only [mem_Icc,mem_union,mem_Iic,mem_Ici] at *;grind,rfl⟩)
  exact .inr (.inl (R.in_others e h t))

theorem split_overlap (lo : 0 < a) (hi : b < 1) (z : ℂ)
    (m : z ∈ R.middle e a b ∩ R.remainder e a b) :
    z = R.curve e a ∨ z = R.curve e b := by
  obtain ⟨⟨t,⟨l,h⟩,rfl⟩,j⟩ := m
  have i : t ∈ Ioo (0 : I) 1 := ⟨lo.trans_le l,h.trans_lt hi⟩
  obtain ⟨u,k,eq⟩ := j.resolve_left (R.not_others e i)
  have q := (R.unique _ _ i _ _ eq.symm).2
  subst u
  exact k.elim (fun r => Or.inl (congrArg _ (le_antisymm r l)))
    (fun r => Or.inr (congrArg _ (le_antisymm h r)))

theorem wrap {a b : I} (lo : 0 < a) (lt : a < b) (hi : b < 1)
    (f p q : I → ℂ) (cp : ContinuousOn p (Iic a ∪ Ici b)) (cq : ContinuousOn q (Icc a b))
    (ep : ∀ t ∈ Iic a ∪ Ici b, exp (p t) = f t) (eq : ∀ t ∈ Icc a b, exp (q t) = f t)
    (start : q a = p a) (stop : q b = p b + period) :
    ∃ r : I → ℂ, Continuous r ∧ r 0 = p 0 ∧ r 1 = p 1 + period ∧ ∀ t, exp (r t) = f t := by
  let r t := if t ≤ a then p t else if t ≤ b then q t else p t + period
  have left (t) (m : t ≤ a) : r t = p t := if_pos m
  have mid (t) (m : t ∈ Icc a b) : r t = q t := by
    rcases m.1.eq_or_lt with e|h
    · subst t;exact (left _ le_rfl).trans start.symm
    simp [r,h.not_ge,m.2]
  have right (t) (m : b ≤ t) : r t = p t + period := by
    rcases m.eq_or_lt with e|h
    · subst t;exact (mid _ (right_mem_Icc.mpr lt.le)).trans stop
    simp [r,h.not_ge,(lt.trans h).not_ge]
  refine ⟨r,?_,left 0 lo.le,right 1 hi.le,fun t => ?_⟩
  · rw [← continuousOn_univ,← Iic_union_Ici (a := b),
      continuousOn_union_iff_of_isClosed isClosed_Iic isClosed_Ici]
    constructor
    · rw [← Iic_union_Icc_eq_Iic lt.le,
        continuousOn_union_iff_of_isClosed isClosed_Iic isClosed_Icc]
      exact ⟨(cp.mono subset_union_left).congr (fun _ m => left _ m),
        cq.congr (fun _ m => mid _ m)⟩
    exact ((cp.mono subset_union_right).add continuousOn_const).congr (fun _ m => right _ m)
  rcases le_total t a with m|m
  · rw [left _ m,ep _ (Or.inl m)]
  rcases le_total t b with n|n
  · rw [mid _ ⟨m,n⟩,eq _ ⟨m,n⟩]
  rw [right _ n,Complex.exp_add,period,Complex.exp_two_pi_mul_I,mul_one,ep _ (Or.inr n)]

theorem single_lift [DecidableEq E] [Finite V] [Finite E] (lo : 0 < a) (lt : a < b) (hi : b < 1) :
    ∃ (f : ℂ → ℂ) (k : E → ℤ), R.LogLift f k ∧ R.edgeClass k ∈ R.faceSpan ∧
      R.LogLift f (Pi.single e 1) := by
  have ne : R.curve e a ≠ R.curve e b :=
    fun h => lt.ne (R.unique e a ⟨lo,lt.trans hi⟩ e b h).2
  obtain ⟨f,k,P,Q,u,j,c,d,eP,eQ,x,y⟩ := R.arc_logs (R.middle_compact e a b)
    (R.remainder_compact e a b) (R.split_cover e a b) ne (R.split_overlap e a b lo hi)
  have outer : MapsTo (R.curve e) (Iic a ∪ Ici b) (R.remainder e a b) :=
    fun t h => .inr ⟨t,h,rfl⟩
  have inner : MapsTo (R.curve e) (Icc a b) (R.middle e a b) := fun t h => ⟨t,h,rfl⟩
  obtain ⟨r,cr,h0,h1,er⟩ := wrap lo lt hi (f ∘ R.curve e) (P ∘ R.curve e) (Q ∘ R.curve e)
    (c.comp (R.curve e).continuous.continuousOn outer)
    (d.comp (R.curve e).continuous.continuousOn inner)
    (fun _ m => eP _ (outer m)) (fun _ m => eQ _ (inner m)) x y
  let q (i : E) := if i = e then r else P ∘ R.curve i
  refine ⟨f,k,u,j,P ∘ R.point,q,fun v => eP _ (.inl (.inl (mem_range_self v))),
    fun i => ?_,fun i t => ?_,fun i => ?_,fun i => ?_⟩
  · by_cases h : i = e
    · simp only [q,if_pos h,cr]
    simp only [q,if_neg h]
    exact c.comp_continuous (R.curve i).continuous (fun t => .inl (R.in_others e h t))
  · by_cases h : i = e
    · subst i;simp [q,er]
    simp only [q,if_neg h,Function.comp_apply]
    exact eP _ (.inl (R.in_others e h t))
  · by_cases h : i = e
    · subst i;simp [q,h0]
    simp [q,h]
  by_cases h : i = e
  · subst i;simp [q,h1]
  simp [q,h]

end
end Xu.UGraph.Representation
