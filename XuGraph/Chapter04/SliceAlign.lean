import XuGraph.Chapter04.SliceWalls

namespace Xu.Dissection
open Set Filter
open scoped Topology
noncomputable section
variable {P I E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {A : Body P I} {T : E → Body P I}

structure Partition (A : Body P I) (T : E → Body P I) : Prop where
  solid : ∀ i, (Core (T i)).Nonempty
  fits : ∀ i, ClosedRegion (T i) ⊆ ClosedRegion A
  cover : ∀ p ∈ ClosedRegion A, ∃ i, p ∈ ClosedRegion (T i)
  separate : ∀ i j, ∀ p ∈ ClosedRegion (T i), p ∈ Core (T j) → i = j

variable [FiniteDimensional ℝ P] [Finite I]

omit [Finite I] in
theorem closure_core (s : (Core A).Nonempty) : closure (Core A) = ClosedRegion A := by
  apply Subset.antisymm (closure_minimal core_in (closed A))
  intro p m
  rw [mem_closure_iff]
  intro U o n
  obtain ⟨z,k⟩ := s
  let l (t : ℝ) := (1-t) • p + t • z
  have a : Continuous l := ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)
  have b : (0 : ℝ) ∈ l ⁻¹' U ∩ Iio 1 := ⟨by simpa [l] using n,show (0 : ℝ) < 1 from zero_lt_one⟩
  obtain ⟨t,⟨u,v⟩,w⟩ := right_mem ((o.preimage a).inter isOpen_Iio) b
  refine ⟨_,u,fun i => ?_⟩
  change t < 1 at v
  simp only [l,map_add,map_smul,smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left (m i) (sub_nonneg.mpr v.le),
    mul_lt_mul_of_pos_left (k i) w]

theorem partition (s : ∀ i, (Core (T i)).Nonempty)
    (f : ∀ i, ClosedRegion (T i) ⊆ ClosedRegion A)
    (c : ∀ p ∈ ClosedRegion A, ∃ i, p ∈ ClosedRegion (T i))
    (d : ∀ i j, ∀ p ∈ Core (T i), p ∈ Core (T j) → i = j) : Partition A T := by
  refine ⟨s,f,c,fun i j p h k => ?_⟩
  rw [← closure_core (s i)] at h
  obtain ⟨q,a,b⟩ := (mem_closure_iff.mp h) _ (core_open _) k
  exact d _ _ q b a

def Slices (A : Body P I) (T : E → Body P I) (B : E → Prop) (d : P) :=
  ∀ j, ¬B j → ∀ (C : Body P I), (C = A ∨ ∃ i, B i ∧ C = T i) → ∀ u v,
    (T j u).n d ≠ 0 → (C v).n d ≠ 0 → (∀ z, (T j u).n d * (C v).n z =
      (C v).n d * (T j u).n z) → False

omit [Finite I] [FiniteDimensional ℝ P] in
theorem wall_at {p : P} (h : p ∈ ClosedRegion A) (k : p ∉ Core A) :
    ∃ i, (A i).n p = (A i).c := by
  by_contra! n
  exact k fun i => lt_of_le_of_ne (h i) (n i)

variable [CompleteSpace P] [Finite E]

theorem Partition.alignment (h : Partition A T) (B : E → Prop)
    (d : P) (bound : ∀ p, BddAbove {t : ℝ | p + t • d ∈ ClosedRegion A})
    (nz : (∀ i, (A i).n ≠ 0) ∧ ∀ j i, (T j i).n ≠ 0)
    (s : Slices A T B d) : ∀ i, B i := by
  classical
  intro i
  by_contra g
  let W : Body P (Option E × I) := fun p => (p.1.elim A T) p.2
  have n : ∀ j, (W j).n ≠ 0 := by
    rintro ⟨_|j,k⟩
    · exact nz.1 k
    exact nz.2 j k
  obtain ⟨p,m,ordinary⟩ := ordinary_line W d (core_open _) (h.solid i) n
  let f (t : ℝ) := p + t • d
  have continuous : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  let side (Q : E → Prop) := ⋃ j : {j // Q j}, f ⁻¹' ClosedRegion (T j.val)
  have k (Q) : IsClosed (side Q) :=
    isClosed_iUnion_of_finite fun j => (closed _).preimage continuous
  let S := side (fun j => ¬ B j)
  have ne : S.Nonempty := ⟨0,mem_iUnion.mpr ⟨⟨i,g⟩,show f 0 ∈ ClosedRegion (T i) by
    simpa [f] using (core_in m)⟩⟩
  have b : BddAbove S := (bound p).mono fun _ a => by
    obtain ⟨j,t⟩ := mem_iUnion.mp a
    exact h.fits j t
  let t := sSup S
  obtain ⟨j,l⟩ := mem_iUnion.mp ((k _).csSup_mem ne b)
  change f t ∈ ClosedRegion (T j.val) at l
  have u : f t ∉ Core (T j.val) := by
    intro e
    obtain ⟨a,r,w⟩ := right_mem ((core_open _).preimage continuous)
      (show t ∈ f ⁻¹' Core (T j.val) from e)
    exact w.not_ge (le_csSup b (mem_iUnion.mpr ⟨j,core_in r⟩ : a ∈ S))
  obtain ⟨x,ex⟩ := wall_at l u
  have z (a : Option E) (d' : a.elim A T = A ∨ ∃ v, B v ∧ a.elim A T = T v)
      (q : f t ∈ ClosedRegion (a.elim A T)) : f t ∈ Core (a.elim A T) := by
    by_contra y
    obtain ⟨v,r⟩ := wall_at q y
    obtain ⟨l,m,b⟩ := ordinary t (some j.val,x) (a,v) ex r
    exact s j.val j.property _ d' x v l m b
  have outer := z none (.inl rfl) (h.fits _ l)
  have none : t ∉ side B := by
    intro r
    obtain ⟨o,k⟩ := mem_iUnion.mp r
    have e := z (some o.val) (.inr ⟨o.val,o.property,rfl⟩) k
    exact j.property ((h.separate _ _ _ l e).symm ▸ o.property)
  obtain ⟨a,⟨a1,a2⟩,r⟩ := right_mem (((core_open A).preimage continuous).inter
    (k B).isOpen_compl) (show t ∈ f ⁻¹' Core A ∩ (side B)ᶜ from ⟨outer,none⟩)
  obtain ⟨v,cv⟩ := h.cover _ (core_in a1)
  by_cases q : B v
  · exact a2 (mem_iUnion.mpr ⟨⟨v,q⟩,cv⟩)
  exact r.not_ge (le_csSup b (mem_iUnion.mpr ⟨⟨v,q⟩,cv⟩ : a ∈ S))

end
end Xu.Dissection
