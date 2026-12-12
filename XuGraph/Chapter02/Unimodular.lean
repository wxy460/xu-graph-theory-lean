import XuGraph.Chapter02.CauchyBinet
import XuGraph.Chapter02.ForestRank
import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular

namespace Xu
open Matrix Function Finset
variable {I E J : Type*} [Fintype I] [DecidableEq I]

def SignedUnit (x : ℝ) := x = 0 ∨ x = 1 ∨ x = -1

theorem signedUnit_iff {x : ℝ} : SignedUnit x ↔ x ∈ Set.range SignType.cast := by
  constructor
  · rintro (rfl|rfl|rfl)
    · exact ⟨0,SignType.coe_zero⟩
    · exact ⟨1,SignType.coe_one⟩
    exact ⟨-1,SignType.coe_neg_one⟩
  rintro ⟨v,rfl⟩
  cases v <;> simp [SignedUnit]

theorem SignedUnit.sq_eq {x : ℝ} (v : SignedUnit x) [Decidable (x ≠ 0)] :
    x ^ 2 = if x ≠ 0 then 1 else 0 := by
  rcases v with h|h|h <;> subst x <;> norm_num

theorem SignedUnit.mul {x y : ℝ} (a : SignedUnit x) (b : SignedUnit y) :
    SignedUnit (x*y) := by
  rcases a with rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl <;> simp [SignedUnit]

def TotallyUnimodular (A : Matrix I E ℝ) := A.IsTotallyUnimodular

def SquareTotallyUnimodular [Fintype E] (A : Matrix I E ℝ) :=
  Fintype.card I = Fintype.card E ∧ TotallyUnimodular A

omit [DecidableEq I] in
theorem square_total_iff (A : Matrix I I ℝ) :
    SquareTotallyUnimodular A ↔ TotallyUnimodular A :=
  and_iff_right rfl

def RowUnimodular (A : Matrix I E ℝ) := ∀ f : I → E, SignedUnit (A.submatrix id f).det

variable [Fintype E] [DecidableEq E]

def Unimodular (A : Matrix I E ℝ) :=
  if Fintype.card I ≤ Fintype.card E then RowUnimodular A else RowUnimodular Aᵀ

omit [DecidableEq E] [Fintype E] in
theorem total_row {A : Matrix I E ℝ} (h : TotallyUnimodular A) : RowUnimodular A :=
  fun f => signedUnit_iff.mpr ((isTotallyUnimodular_iff_fintype A).mp h I id f)

theorem total_unimodular {A : Matrix I E ℝ} (h : TotallyUnimodular A) : Unimodular A := by
  unfold Unimodular
  split
  · exact total_row h
  exact total_row (A := Aᵀ) (IsTotallyUnimodular.transpose h)

omit [DecidableEq I] [Fintype E] [DecidableEq E] in
theorem BasisMatrix.index_card {U : Submodule ℝ (E → ℝ)} {A : Matrix I E ℝ}
    (a : BasisMatrix A U) : Fintype.card I = Module.finrank ℝ U := by
  rw [← a.2,finrank_span_eq_card a.1]

theorem BasisMatrix.row_iff {U : Submodule ℝ (E → ℝ)} {A : Matrix I E ℝ}
    (a : BasisMatrix A U) : Unimodular A ↔ RowUnimodular A := by
  have h : Fintype.card I ≤ Fintype.card E := by
    rw [a.index_card,← Module.finrank_pi ℝ]
    exact U.finrank_le
  rw [Unimodular,if_pos h]

omit [Fintype E] [DecidableEq E] in
theorem selected_columns {A : Matrix I E ℝ} (S : Finset E) (q : I ≃ S) :
    (A.submatrix id (fun i => (q i).val)).det ≠ 0 ↔
    LinearIndependent ℝ (columnsOn A S).col := by
  rw [← linearIndependent_equiv q]
  change _ ↔ LinearIndependent ℝ (A.submatrix id (fun i => (q i).val)).col
  rw [linearIndependent_cols_iff_isUnit,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]

omit [Fintype E] [DecidableEq E] in
theorem gram_minor {A : Matrix I E ℝ} (h : RowUnimodular A) (S : Finset E)
    (n : S.card = Fintype.card I) [Decidable (LinearIndependent ℝ (columnsOn A S).col)] :
    (columnsOn A S * (columnsOn A S)ᵀ).det =
    if LinearIndependent ℝ (columnsOn A S).col then 1 else 0 := by
  let q : I ≃ S := Fintype.equivOfCardEq (by rw [Fintype.card_coe,n])
  rw [Binet.minor_square _ q]
  change (A.submatrix id (fun i => (q i).val)).det ^ 2 = _
  rw [(h _).sq_eq]
  exact if_congr (selected_columns S q) rfl rfl

open scoped Classical in
theorem gram_count {A : Matrix I E ℝ} (h : RowUnimodular A) :
    (A * Aᵀ).det = (((univ : Finset E).powersetCard (Fintype.card I)).filter
      fun S => LinearIndependent ℝ (columnsOn A S).col).card := by
  rw [Binet.gram,card_filter,Nat.cast_sum]
  refine sum_congr rfl fun S m => ?_
  rw [Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  exact gram_minor h S (mem_powersetCard.mp m).2

end Xu
