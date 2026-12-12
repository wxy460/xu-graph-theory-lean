import XuGraph.Chapter02.TreeCounts
import XuGraph.Chapter02.ReducedIncidence

namespace Xu
open Finset Matrix Function
variable {V E I : Type*}

theorem SignedUnit.pow {x : ℝ} (v : SignedUnit x) (n : ℕ) : SignedUnit (x^n) := by
  induction n with
  | zero => simp [SignedUnit]
  | succ n ih => rw [pow_succ];exact ih.mul v

theorem column_sum_zero [Fintype I] [DecidableEq I] [Nonempty I]
    (A : Matrix I I ℝ) (h : ∀ j, ∑ i, A i j = 0) : A.det = 0 := by
  by_contra n
  have z : ∑ i, (1 : ℝ) • A i = 0 := by
    simp only [one_smul]
    funext j
    rw [Finset.sum_apply,h]
    rfl
  have li : LinearIndependent ℝ (fun i => A i) := linearIndependent_rows_of_det_ne_zero n
  have u := Fintype.linearIndependent_iff.mp li (fun _ => (1 : ℝ)) z (Classical.arbitrary I)
  exact (one_ne_zero : (1 : ℝ) ≠ 0) u

namespace DGraph
variable (D : DGraph V E) [DecidableEq V]

theorem incidence_sign (x : V) (e : E) : SignedUnit (D.realIncidence x e) := by
  by_cases a : D.tail e = x <;> by_cases b : D.head e = x <;>
    simp [SignedUnit,realIncidence,incidence,a,b]

theorem column_singleton [Fintype I] (f : I → V) (hf : Injective f) (e : E)
    (n : ∑ i, D.realIncidence (f i) e ≠ 0) :
    ∃ i, ∀ k, k ≠ i → D.realIncidence (f k) e = 0 := by
  classical
  by_cases a : ∃ i, D.tail e = f i
  · obtain ⟨i,hi⟩ := a
    by_cases b : ∃ j, D.head e = f j
    · obtain ⟨j,hj⟩ := b
      exfalso
      apply n
      simp [realIncidence,incidence,hi,hj,hf.eq_iff,sum_sub_distrib]
    push Not at b
    exact ⟨i,fun k m => by simp [realIncidence,incidence,hi,hf.eq_iff,Ne.symm m,b k]⟩
  push Not at a
  by_cases b : ∃ j, D.head e = f j
  · obtain ⟨j,hj⟩ := b
    exact ⟨j,fun k m => by simp [realIncidence,incidence,hj,hf.eq_iff,Ne.symm m,a k]⟩
  push Not at b
  exfalso
  exact n (sum_eq_zero (fun k _ => by simp [realIncidence,incidence,a k,b k]))

theorem incidence_total : TotallyUnimodular D.realIncidence := by
  intro n f g hf hg
  apply signedUnit_iff.mp
  induction n with
  | zero => rw [det_isEmpty];exact .inr (.inl rfl)
  | succ n ih =>
    let A := D.realIncidence.submatrix f g
    change SignedUnit A.det
    by_cases all : ∀ j, ∑ i, A i j = 0
    · exact .inl (column_sum_zero A all)
    push Not at all
    obtain ⟨j,hj⟩ := all
    obtain ⟨i,h⟩ := D.column_singleton f hf (g j) hj
    rw [det_succ_column A j,sum_eq_single_of_mem i (mem_univ i)]
    · apply SignedUnit.mul (SignedUnit.mul (SignedUnit.pow (x := -1) (.inr (.inr rfl)) _)
        (D.incidence_sign (f i) (g j)))
      unfold A
      rw [submatrix_submatrix]
      exact ih _ _ (hf.comp Fin.succAbove_right_injective) (hg.comp Fin.succAbove_right_injective)
    intro k _ ne
    rw [show A k j = 0 from h k ne,mul_zero,zero_mul]

theorem reduced_total (v : V) : TotallyUnimodular (D.reducedIncidence v) :=
  Matrix.IsTotallyUnimodular.submatrix _ _ D.incidence_total

theorem reduced_unimodular [Fintype V] [Fintype E] [DecidableEq E] (v : V) :
    Unimodular (D.reducedIncidence v) := total_unimodular (D.reduced_total v)

theorem matrix_tree [Fintype V] [Fintype E] [DecidableEq E] (c : D.Connected) (v : V) :
    (D.reducedIncidence v * (D.reducedIncidence v)ᵀ).det = (D.treeCount : ℝ) := by
  rw [D.cut_gram (D.reduced_basis c v) (D.reduced_unimodular v),treeCount,UGraph.treeCount,
    D.underlying.trees_eq_forests (D.connected_underlying.mp c)]

end DGraph
end Xu
