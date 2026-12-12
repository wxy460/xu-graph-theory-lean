import XuGraph.Chapter03.EdgeClasses

namespace Xu.UGraph.Representation
open Set PlaneLog
noncomputable section
variable {V E : Type*} {G : UGraph V E} (R : G.PlaneGraph)

abbrev BoundedFace := {U : R.Face // R.InteriorFace U}

def index {x : ℂ} (p : x ∉ R.carrier) := R.edgeClass (R.charge p)

def faceIndex (U : R.Face) := R.index U.anchor_out

def innerIndex (U : R.BoundedFace) := R.faceIndex U.val

def faceSpan := Submodule.span ℚ (range R.innerIndex)

variable [Finite V] [Finite E]

theorem index_on (U : R.Face) {x : ℂ} (m : x ∈ U.points) :
    R.index (U.outside m) = R.faceIndex U := by
  have z := ((R.charge_lift (U.outside m)).div (R.charge_lift U.anchor_out)).class_vanish
    (same_region R.compact.isClosed U m U.anchor_mem)
  rw [R.class_sub,sub_eq_zero] at z
  exact z

theorem exterior_zero (U : R.Face) (h : R.ExteriorFace U) : R.faceIndex U = 0 :=
  (R.charge_lift U.anchor_out).class_vanish (exterior_log R.compact U U.anchor_mem h)

theorem index_mem {x : ℂ} (h : x ∉ R.carrier) : R.index h ∈ R.faceSpan := by
  let U : R.Face := Region.atPoint h
  rw [R.index_on U (Region.contains h)]
  by_cases b : R.InteriorFace U
  · exact Submodule.subset_span (Set.mem_range_self (f := R.innerIndex) ⟨U,b⟩)
  rw [R.exterior_zero _ b];exact Submodule.zero_mem _

theorem inner_independent : LinearIndependent ℚ R.innerIndex := by
  classical
  apply linearIndependent_iff'.mpr
  intro s q eq
  obtain ⟨d,m,dn,mq⟩ := common_multiple s q
  let p := fun i : R.BoundedFace => i.val.anchor
  let a := fun i : R.BoundedFace => R.charge i.val.anchor_out
  have z : R.edgeClass (∑ i ∈ s, fun e => m i * a i e) = 0 := by
    rw [R.class_weighted]
    have v := congrArg ((d : ℚ) • ·) eq
    simp only [Finset.smul_sum,smul_zero] at v
    refine Eq.trans (Finset.sum_congr rfl ?_) v
    intro i h
    rw [mq i h,mul_smul]
    rfl
  have lift := LogLift.product s (F := fun i z => puncture (p i) z ^ m i)
    (v := fun i e => m i * a i e) (fun i => (R.charge_lift i.val.anchor_out).zpow (m i))
  obtain ⟨n,nn,h⟩ := lift.power_log z
  have obstruction := product_obstruction R.compact.isClosed
    (fun i : R.BoundedFace => i.val) Subtype.val_injective (fun i => i.property) s
    (fun i => m i * n) (h.congr (by
      intro x _
      simp only [← Finset.prod_zpow,zpow_mul,p]))
  intro i e
  have zero : m i = 0 := (mul_eq_zero.mp (obstruction i e)).resolve_right nn
  apply (mul_eq_zero.mp (show (d : ℚ) * q i = 0 by rw [← mq i e,zero,Int.cast_zero])).resolve_left
  exact_mod_cast dn

theorem inner_finite : Finite R.BoundedFace := R.inner_independent.finite

theorem outer_singleton : Subsingleton {U : R.Face // ¬ R.InteriorFace U} :=
  ⟨fun U W => Subtype.ext (U.val.unique_exterior W.val R.compact U.property W.property)⟩

theorem faces_finite : Finite R.Face := by
  classical
  letI := R.inner_finite
  letI := R.outer_singleton
  exact Finite.of_surjective (Equiv.sumCompl R.InteriorFace) (Equiv.sumCompl _).surjective

theorem count_inner : R.faceCount = Nat.card R.BoundedFace + 1 := by
  classical
  letI := R.inner_finite
  letI := R.outer_singleton
  have one : Nat.card {U : R.Face // ¬R.InteriorFace U} = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨R.outer_singleton,
      ⟨⟨R.exterior_unique.exists.choose,R.exterior_unique.exists.choose_spec⟩⟩⟩
  rw [faceCount,← Nat.card_congr (Equiv.sumCompl R.InteriorFace),Nat.card_sum,one]

theorem face_span_dimension : Module.finrank ℚ R.faceSpan + 1 = R.faceCount := by
  letI := R.inner_finite
  letI := Fintype.ofFinite R.BoundedFace
  rw [R.count_inner,Nat.card_eq_fintype_card,faceSpan,finrank_span_eq_card R.inner_independent]

omit [Finite V] [Finite E] in
theorem euler_upper [Fintype V] [Fintype E] :
    G.order + R.faceCount ≤ G.size + G.components + 1 := by
  have h := R.class_dimension
  have k := R.faceSpan.finrank_le
  rw [← R.face_span_dimension]
  omega

end
end Xu.UGraph.Representation
