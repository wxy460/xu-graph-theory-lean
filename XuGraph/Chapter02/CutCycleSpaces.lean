import XuGraph.Chapter02.GraphWeights
import Mathlib.LinearAlgebra.Matrix.DotProduct

namespace Xu.DGraph
open Matrix Finset
variable {V E : Type*} (D : DGraph V E) {f g : E → ℝ}

noncomputable def potentialDiff (p : V → ℝ) : E → ℝ :=
  fun e => p (D.tail e) - p (D.head e)

def CutVector (g : E → ℝ) := ∃ p, D.potentialDiff p = g

noncomputable def sidePotential (S : Set V) : V → ℝ := by
  classical
  exact fun v => if v ∈ S then 1 else 0

noncomputable def cutSign (S : Set V) : E → ℝ := by
  classical
  exact fun e => if D.Leaves S e then 1 else if D.Enters S e then -1 else 0

theorem cut_potential (S : Set V) : D.potentialDiff (sidePotential S) = D.cutSign S := by
  classical
  funext e
  by_cases a : D.tail e ∈ S <;> by_cases b : D.head e ∈ S <;>
    simp [cutSign,potentialDiff,sidePotential,Leaves,Enters,a,b]

theorem cutSign_vector (S : Set V) : D.CutVector (D.cutSign S) :=
  ⟨sidePotential S,D.cut_potential S⟩

variable [Fintype E]

def CycleVector (f : E → ℝ) := ∀ v : V, D.outWeight f {v} = D.inWeight f {v}

theorem cut_dot (S : Set V) (f : E → ℝ) :
    D.cutSign S ⬝ᵥ f = D.outWeight f S - D.inWeight f S := by
  classical
  unfold dotProduct outWeight inWeight
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  by_cases a : D.tail e ∈ S <;> by_cases b : D.head e ∈ S <;>
    simp [cutSign,Leaves,Enters,a,b]

variable [DecidableEq V]

noncomputable def cycleSpace : Submodule ℝ (E → ℝ) := LinearMap.ker D.realIncidence.mulVecLin

omit [Fintype E] in
theorem incidence_row_cut (v : V) : D.realIncidence.row v = D.cutSign {v} := by
  classical
  rw [← D.cut_potential]
  funext e
  simp [potentialDiff,sidePotential,Matrix.row,realIncidence,incidence]

theorem incidence_flow (f : E → ℝ) (v : V) :
    (D.realIncidence *ᵥ f) v = D.outWeight f {v} - D.inWeight f {v} := by
  change D.realIncidence.row v ⬝ᵥ f = _
  rw [D.incidence_row_cut,cut_dot]

theorem mem_cycleSpace : f ∈ D.cycleSpace ↔ D.CycleVector f := by
  rw [cycleSpace,LinearMap.mem_ker,mulVecLin_apply,funext_iff]
  simp only [incidence_flow,Pi.zero_apply,sub_eq_zero,CycleVector]

variable [Fintype V]

noncomputable def cutSpace : Submodule ℝ (E → ℝ) := LinearMap.range D.realIncidenceᵀ.mulVecLin

omit [Fintype E] in
theorem mem_cutSpace : g ∈ D.cutSpace ↔ D.CutVector g := by
  simp only [cutSpace,LinearMap.mem_range,CutVector,mulVecLin_apply,funext_iff,
    incidence_difference,potentialDiff]

omit [Fintype E] in
theorem row_span : D.cutSpace = Submodule.span ℝ (Set.range D.realIncidence.row) := by
  rw [cutSpace,range_mulVecLin,col_transpose]

theorem orthogonal (a : g ∈ D.cutSpace) (b : f ∈ D.cycleSpace) : g ⬝ᵥ f = 0 := by
  obtain ⟨p,rfl⟩ := a
  rw [cycleSpace,LinearMap.mem_ker,mulVecLin_apply] at b
  rw [mulVecLin_apply,mulVec_transpose,← dotProduct_mulVec,b,dotProduct_zero]

theorem cycle_iff_all_cuts : D.CycleVector f ↔ ∀ S, D.outWeight f S = D.inWeight f S := by
  refine ⟨fun h S => ?_,fun h v => h {v}⟩
  rw [← sub_eq_zero,← D.cut_dot]
  exact D.orthogonal (D.mem_cutSpace.mpr (D.cutSign_vector S)) (D.mem_cycleSpace.mpr h)

theorem cycle_orthogonal : f ∈ D.cycleSpace ↔ ∀ g ∈ D.cutSpace, g ⬝ᵥ f = 0 := by
  refine ⟨fun h _ b => D.orthogonal b h,fun h => D.mem_cycleSpace.mpr (fun v => ?_)⟩
  rw [← sub_eq_zero,← D.cut_dot]
  exact h _ (D.mem_cutSpace.mpr (D.cutSign_vector _))

theorem space_finranks :
    Module.finrank ℝ D.cutSpace + Module.finrank ℝ D.cycleSpace = D.size := by
  change D.realIncidenceᵀ.rank + Module.finrank ℝ (LinearMap.ker D.realIncidence.mulVecLin) = _
  rw [rank_transpose,rank,LinearMap.finrank_range_add_finrank_ker,Module.finrank_pi]
  rfl

theorem direct_sum : IsCompl D.cutSpace D.cycleSpace := by
  have h : Disjoint D.cutSpace D.cycleSpace := Submodule.disjoint_def.mpr
    fun _ a b => dotProduct_self_eq_zero.mp (D.orthogonal a b)
  exact ⟨h,codisjoint_iff.mpr (Submodule.eq_top_of_disjoint _ _
    (D.edge_dimension.trans D.space_finranks.symm).le h)⟩

theorem cut_orthogonal : g ∈ D.cutSpace ↔ ∀ f ∈ D.cycleSpace, g ⬝ᵥ f = 0 := by
  refine ⟨fun h _ b => D.orthogonal h b,fun h => ?_⟩
  have all : g ∈ D.cutSpace ⊔ D.cycleSpace := by rw [D.direct_sum.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨a,u,b,v,rfl⟩ := Submodule.mem_sup.mp all
  have k := h _ v
  rw [add_dotProduct,D.orthogonal u v,zero_add,dotProduct_self_eq_zero] at k
  rwa [k,add_zero]

theorem cut_dimension : Module.finrank ℝ D.cutSpace = D.order - D.components := by
  change D.realIncidenceᵀ.rank = _
  rw [rank_transpose,← D.incidence_rank,Nat.add_sub_cancel]

theorem cycle_dimension : Module.finrank ℝ D.cycleSpace = D.size + D.components - D.order := by
  have e := D.space_finranks
  rw [D.cut_dimension] at e
  have c := D.incidence_rank
  omega

end Xu.DGraph
