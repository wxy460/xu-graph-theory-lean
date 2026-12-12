import XuGraph.Chapter02.VectorSupport

namespace Xu
open Finset Matrix
variable {I J V E : Type*} {A : Matrix I E ℝ} {U : Submodule ℝ (E → ℝ)}

def BasisMatrix (A : Matrix I E ℝ) (U : Submodule ℝ (E → ℝ)) :=
  LinearIndependent ℝ A.row ∧ Submodule.span ℝ (Set.range A.row) = U

def columnsOn (A : Matrix I E ℝ) (R : Finset E) : Matrix I R ℝ :=
  A.submatrix id Subtype.val

namespace BasisMatrix

theorem row_mem (h : BasisMatrix A U) (i : I) : A.row i ∈ U := by
  rw [← h.2]
  exact Submodule.subset_span (Set.mem_range_self i)

theorem of_dimension [Fintype I] [Fintype E] (li : LinearIndependent ℝ A.row)
    (rows : ∀ i, A.row i ∈ U) (n : Module.finrank ℝ U = Fintype.card I) : BasisMatrix A U := by
  refine ⟨li,Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr ?_) ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact rows i
  rw [finrank_span_eq_card li,n]

variable [Fintype E]

theorem vanishes [Fintype I] (h : BasisMatrix A U) (f : E → ℝ) :
    A *ᵥ f = 0 ↔ ∀ g ∈ U, g ⬝ᵥ f = 0 := by
  constructor
  · intro z g m
    rw [← h.2,Submodule.mem_span_range_iff_exists_fun] at m
    obtain ⟨c,rfl⟩ := m
    rw [sum_dotProduct]
    apply sum_eq_zero
    intro i _
    have a : A.row i ⬝ᵥ f = 0 := congrFun z i
    rw [smul_dotProduct,a,smul_zero]
  exact fun b => funext fun i => b _ (h.row_mem i)

theorem multiply_restrict (A : Matrix I E ℝ) (R : Finset E) (f : E → ℝ)
    (s : SupportedIn R f) : A *ᵥ f = columnsOn A R *ᵥ (fun i => f i.val) := by
  funext i
  change ∑ e, A i e * f e = ∑ e : R, A i e.val * f e.val
  rw [← sum_subset (f := fun e => A i e * f e) (subset_univ R)
    (fun e _ n => by simp only [s _ n,mul_zero])]
  exact sum_subtype _ (fun _ => Iff.rfl) _

theorem independent_iff (A : Matrix I E ℝ) (R : Finset E) :
    LinearIndependent ℝ (columnsOn A R).col ↔
      ¬∃ f : E → ℝ, A *ᵥ f = 0 ∧ f ≠ 0 ∧ SupportedIn R f := by
  classical
  rw [← Matrix.mulVec_injective_iff,← Matrix.coe_mulVecLin,← LinearMap.ker_eq_bot,
    Matrix.ker_mulVecLin_eq_bot_iff]
  constructor
  · rintro h ⟨f,z,n,s⟩
    rw [multiply_restrict A R f s] at z
    apply n
    funext e
    by_cases m : e ∈ R
    · exact congrFun (h _ z) ⟨e,m⟩
    exact s e m
  intro no g z
  by_contra n
  let f : E → ℝ := fun e => if h : e ∈ R then g ⟨e,h⟩ else 0
  have eq : (fun e : R => f e.val) = g := funext fun i => dif_pos i.property
  have s : SupportedIn R f := fun _ m => dif_neg m
  refine no ⟨f,?_,fun a => n ?_,s⟩
  · rwa [multiply_restrict A R f s,eq]
  rw [← eq,a]
  rfl

end BasisMatrix

namespace DGraph
variable (D : DGraph V E) [DecidableEq V] [Fintype V] [Fintype E] [Fintype I]

theorem cut_columns (h : BasisMatrix A D.cutSpace) (R : Finset E) :
    LinearIndependent ℝ (columnsOn A R).col ↔ (D.underlying.onEdges R).Forest := by
  rw [BasisMatrix.independent_iff,D.underlying.forest_no_cycle]
  simp_rw [h.vanishes,← D.cycle_orthogonal,D.cycle_support_iff]
  simp only [not_exists,not_and]

theorem cycle_columns (h : BasisMatrix A D.cycleSpace) (R : Finset E) :
    LinearIndependent ℝ (columnsOn A R).col ↔ ∀ B ⊆ R, ¬ D.underlying.Bond B := by
  have z (f) : A *ᵥ f = 0 ↔ f ∈ D.cutSpace := by
    rw [h.vanishes,D.cut_orthogonal]
    exact forall_congr' fun g => imp_congr_right fun _ => by rw [dotProduct_comm]
  rw [BasisMatrix.independent_iff]
  simp_rw [z,D.cut_support_iff]
  simp only [not_exists,not_and]

end DGraph
end Xu
