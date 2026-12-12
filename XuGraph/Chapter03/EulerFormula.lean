import XuGraph.Chapter03.SingleEdge
import XuGraph.Chapter02.FundamentalCycles

namespace Xu.UGraph.Representation
open Set PlaneLog unitInterval
noncomputable section
variable {V E : Type*} {G : UGraph V E} {R : G.PlaneGraph} {f : ℂ → ℂ} {a b : E → ℤ}

theorem LogLift.nonzero (u : R.LogLift f a) : ∀ x ∈ R.carrier, f x ≠ 0 := by
  obtain ⟨p,q,m,_,v,_⟩ := u
  rintro x (⟨z,rfl⟩|h)
  · rw [← m];exact Complex.exp_ne_zero _
  obtain ⟨e,t,rfl⟩ := mem_iUnion.mp h
  rw [← v];exact Complex.exp_ne_zero _

theorem LogLift.unique_class (u : R.LogLift f a) (v : R.LogLift f b) :
    R.edgeClass a = R.edgeClass b := by
  have h := (u.div v).class_vanish ((constant (a := 1) one_ne_zero).congr
    fun z m => (div_self (u.nonzero z m)).symm)
  rwa [R.class_sub,sub_eq_zero] at h

variable (R) [Finite V] [Finite E]

theorem single_mem [DecidableEq E] (e : E) :
    R.gradient.range.mkQ (Pi.single e 1) ∈ R.faceSpan := by
  obtain ⟨b,m,n⟩ := exists_between (show (0 : I) < 1 from zero_lt_one)
  obtain ⟨a,j,k⟩ := exists_between m
  obtain ⟨_,_,h,p,q⟩ := R.single_lift e a b j k n
  rw [h.unique_class q] at p
  have eq : (fun i => (((Pi.single e 1 : E → ℤ) i) : ℚ)) = Pi.single e 1 := by
    ext i
    simp [Pi.single_apply]
  rwa [edgeClass,eq] at p

theorem face_span_top : R.faceSpan = ⊤ := by
  classical
  letI := Fintype.ofFinite E
  apply top_unique
  intro x _
  obtain ⟨q,rfl⟩ := R.gradient.range.mkQ_surjective x
  have h : (∑ i, q i • Pi.basisFun ℚ E i) = q := by
    simpa using (Pi.basisFun ℚ E).sum_repr q
  rw [← h,map_sum]
  refine Submodule.sum_mem R.faceSpan fun e _ => ?_
  rw [map_smul,Pi.basisFun_apply]
  exact R.faceSpan.smul_mem _ (R.single_mem e)

def faceBasis : Module.Basis R.BoundedFace ℚ R.EdgeClasses :=
  Module.Basis.mk R.inner_independent R.face_span_top.ge

theorem face_basis_apply (i : R.BoundedFace) : R.faceBasis i = R.innerIndex i := by
  rw [faceBasis,Module.Basis.mk_apply]

theorem dimension_faces : Module.finrank ℚ R.EdgeClasses + 1 = R.faceCount := by
  have h := R.face_span_dimension
  rwa [R.face_span_top,finrank_top] at h

theorem faces_positive : 0 < R.faceCount := by rw [← R.dimension_faces];omega

theorem invariant (T : G.PlaneGraph) : R.faceCount = T.faceCount := by
  letI := Fintype.ofFinite V
  letI := Fintype.ofFinite E
  rw [← R.dimension_faces,← T.dimension_faces]
  have a := R.class_dimension
  have b := T.class_dimension
  omega

end
noncomputable section
variable {V E : Type*} {G : UGraph V E} (R : G.PlaneGraph) [Fintype V] [Fintype E]

theorem euler_lower : G.size + G.components + 1 ≤ G.order + R.faceCount := by
  rw [← R.dimension_faces]
  have h := R.class_dimension
  omega

theorem euler_components : G.order + R.faceCount = G.size + G.components + 1 :=
  le_antisymm R.euler_upper R.euler_lower

theorem euler (h : G.Connected) : G.order + R.faceCount = G.size + 2 := by
  rw [R.euler_components,G.connected_iff_one.mp h]

theorem faces_cycle_rank : R.faceCount = G.cycleRank + 1 := by
  have h := R.euler_components
  have p := R.faces_positive
  rw [cycleRank]
  omega

theorem forest_iff_one : G.Forest ↔ R.faceCount = 1 := by
  rw [G.forest_size]
  have h := R.euler_components
  omega

theorem cycle_iff_faces : (∃ n, Chain.CycleLength G.step n) ↔ 2 ≤ R.faceCount := by
  have f := R.forest_iff_one
  rw [Forest,Chain.Acyclic] at f
  have p := R.faces_positive
  by_cases e : ∃ n, Chain.CycleLength G.step n
  · have k : R.faceCount ≠ 1 := fun t => f.mpr t e
    exact iff_of_true e (by omega)
  exact iff_of_false e (by rw [f.mp e];decide)

end
end Xu.UGraph.Representation
