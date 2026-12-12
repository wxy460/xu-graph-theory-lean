import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Field

namespace Xu.Perron
open Matrix Finset
noncomputable section

variable {V : Type*} [Fintype V] (A : Matrix V V ℝ) {x : V → ℝ} {r : ℝ}

def feasible : Set (ℝ × (V → ℝ)) :=
  {p | 0 ≤ p.1 ∧ p.2 ∈ stdSimplex ℝ V ∧ ∀ i, p.1 * p.2 i ≤ (A *ᵥ p.2) i}

def bound : ℝ := ∑ j, ∑ i, A i j

theorem normalized (nr : 0 ≤ r) (nx : ∀ i, 0 ≤ x i) (pos : 0 < ∑ i, x i)
    (le : ∀ i, r * x i ≤ (A *ᵥ x) i) :
    (r,fun i => x i / ∑ j, x j) ∈ feasible A := by
  refine ⟨nr,⟨fun i => div_nonneg (nx i) pos.le,?_⟩,?_⟩
  · rw [← sum_div,div_self pos.ne']
  intro i
  simp only [mulVec,dotProduct,← mul_div_assoc,← sum_div]
  exact div_le_div_of_nonneg_right (le i) pos.le

theorem feasible_bound (nn : ∀ i j, 0 ≤ A i j) {p : ℝ × (V → ℝ)}
    (h : p ∈ feasible A) : p.1 ≤ bound A := by
  obtain ⟨_,⟨nonneg,total⟩,le⟩ := h
  calc
    p.1 = ∑ i, p.1 * p.2 i := by rw [← mul_sum,total,mul_one]
    _ ≤ ∑ i, (A *ᵥ p.2) i := sum_le_sum fun i _ => le i
    _ ≤ bound A := by
      simp only [mulVec,dotProduct,bound]
      rw [sum_comm]
      refine sum_le_sum fun j _ => sum_le_sum fun i _ => mul_le_of_le_one_right (nn i j) ?_
      exact (single_le_sum (fun i _ => nonneg i) (mem_univ j)).trans total.le

theorem compact (nn : ∀ i j, 0 ≤ A i j) : IsCompact (feasible A) := by
  apply (isCompact_Icc.prod (isCompact_stdSimplex ℝ V)).of_isClosed_subset
    (s := Set.Icc 0 (bound A) ×ˢ stdSimplex ℝ V)
  · have closed : IsClosed {p : ℝ × (V → ℝ) | ∀ i, p.1 * p.2 i ≤ (A *ᵥ p.2) i} := by
      rw [Set.setOf_forall]
      refine isClosed_iInter fun i => isClosed_le ?_ ?_
      · exact continuous_fst.mul ((continuous_apply i).comp continuous_snd)
      exact continuous_finset_sum _ fun j _ =>
        continuous_const.mul ((continuous_apply j).comp continuous_snd)
    exact (isClosed_le continuous_const continuous_fst).inter
      (((isClosed_stdSimplex ℝ V).preimage continuous_snd).inter closed)
  exact fun _ h => ⟨⟨h.1,feasible_bound A nn h⟩,h.2.1⟩

theorem maps_positive (pos : ∀ i j, 0 < A i j) (nx : ∀ i, 0 ≤ x i) (j : V)
    (hx : 0 < x j) (i : V) : 0 < (A *ᵥ x) i :=
  sum_pos' (fun y _ => mul_nonneg (pos i y).le (nx y))
    ⟨j,mem_univ _,mul_pos (pos i j) hx⟩

variable [Nonempty V]

theorem maximum (nn : ∀ i j, 0 ≤ A i j) :
    ∃ p ∈ feasible A, ∀ q ∈ feasible A, q.1 ≤ p.1 := by
  have nonempty : (feasible A).Nonempty := by
    refine ⟨_,normalized A (r := 0) (x := fun _ => 1) le_rfl (fun _ => zero_le_one)
      (sum_pos (fun _ _ => zero_lt_one) univ_nonempty) ?_⟩
    intro i
    rw [zero_mul]
    exact sum_nonneg fun j _ => mul_nonneg (nn i j) zero_le_one
  obtain ⟨p,h,m⟩ := (compact A nn).exists_isMaxOn nonempty continuous_fst.continuousOn
  exact ⟨p,h,fun _ k => m k⟩

theorem strict_improvement (nx : ∀ i, 0 < x i) (nr : 0 ≤ r)
    (lt : ∀ i, r * x i < (A *ᵥ x) i) : ∃ p ∈ feasible A, r < p.1 := by
  obtain ⟨i,_,mi⟩ := univ.exists_min_image (fun j => (A *ᵥ x) j / x j) univ_nonempty
  have better := (lt_div_iff₀ (nx i)).mpr (lt i)
  exact ⟨_,normalized A (nr.trans better.le) (fun j => (nx j).le)
    (sum_pos (fun j _ => nx j) univ_nonempty)
    (fun j => (le_div_iff₀ (nx j)).mp (mi j (mem_univ _))),better⟩

theorem positive_eigenpair (pos : ∀ i j, 0 < A i j) :
    ∃ p ∈ feasible A, (∀ q ∈ feasible A, q.1 ≤ p.1) ∧ A *ᵥ p.2 = p.1 • p.2 := by
  obtain ⟨p,h,m⟩ := maximum A (fun i j => (pos i j).le)
  refine ⟨p,h,m,?_⟩
  obtain ⟨nr,⟨nx,total⟩,le⟩ := h
  obtain ⟨j,_,ne⟩ := exists_ne_zero_of_sum_ne_zero (total.trans_ne one_ne_zero)
  have px := maps_positive A pos nx j ((nx j).lt_of_ne ne.symm)
  by_contra diff
  obtain ⟨i,hi⟩ := Function.ne_iff.mp diff
  have gap : ∀ j, 0 ≤ (A *ᵥ p.2 - p.1 • p.2) j := fun j => sub_nonneg.mpr (le j)
  have strict : 0 < (A *ᵥ p.2 - p.1 • p.2) i :=
    sub_pos.mpr ((le i).lt_of_ne hi.symm)
  have step (k) := maps_positive A pos gap i strict k
  simp only [mulVec_sub,mulVec_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_pos] at step
  obtain ⟨q,hq,gt⟩ := strict_improvement A px nr step
  exact gt.not_ge (m q hq)

end
end Xu.Perron
