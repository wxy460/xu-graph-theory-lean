import XuGraph.Chapter01.GraphSpectrum
import Mathlib.GroupTheory.Perm.Cycle.Type

namespace Xu.Spectrum

open Matrix Polynomial Finset Equiv
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def cycleCount (S : Finset V) (σ : Perm V) :=
  σ.cycleType.card + (S.card - σ.support.card)

def cycleWeight (A : Matrix V V ℕ) (S : Finset V) (σ : Perm V) : ℂ :=
  if σ.support ⊆ S then (-1:ℂ) ^ cycleCount S σ * ∏ x ∈ S, (A x (σ x):ℂ) else 0

theorem perm_parity (σ : Perm V) {S : Finset V} (sub : σ.support ⊆ S) :
    ((Perm.sign σ : ℤ) : ℂ) * (-1:ℂ)^S.card = (-1:ℂ)^cycleCount S σ := by
  rw [Perm.sign_of_cycleType,Perm.sum_cycleType,Units.val_pow_eq_pow_val]
  simp only [Units.val_neg,Units.val_one,Int.cast_pow,Int.cast_neg,Int.cast_one]
  rw [← pow_add,show σ.support.card + σ.cycleType.card + S.card =
    2*σ.support.card + cycleCount S σ by unfold cycleCount;have := card_le_card sub;omega,
    pow_add,pow_mul]
  simp

theorem outside_fixed (σ : Perm V) (S : Finset V) :
    (∀ x ∈ univ \ S, σ x = x) ↔ σ.support ⊆ S := by
  simp only [mem_sdiff,mem_univ,true_and,Finset.subset_iff,Perm.mem_support]
  exact ⟨fun h x hx => by_contra fun m => hx (h x m),
    fun h x hx => by_contra fun m => hx (h m)⟩

theorem cycle_term (A : Matrix V V ℕ) (σ : Perm V) (S : Finset V) :
    ((Perm.sign σ : ℤ) : ℂ[X]) *
      ((∏ x ∈ S, -C (A x (σ x) : ℂ)) * ∏ x ∈ univ \ S, (if σ x = x then X else 0)) =
      C (cycleWeight A S σ) * X^(Fintype.card V - S.card) := by
  simp only [Finset.prod_ite_zero,outside_fixed,Finset.prod_const,card_sdiff_of_subset (subset_univ S),
    card_univ,cycleWeight]
  split
  next sub =>
    rw [← mul_assoc,← perm_parity σ sub,map_mul,map_mul,map_prod]
    simp only [map_intCast,map_pow,map_neg,map_one]
    rw [mul_assoc _ ((-1 : ℂ[X]) ^ S.card),← Finset.prod_const,← Finset.prod_mul_distrib]
    simp
  simp

theorem cycle_expansion (A : Matrix V V ℕ) :
    characteristic A = ∑ σ : Perm V, ∑ S ∈ (univ : Finset V).powerset,
      C (cycleWeight A S σ) * X^(Fintype.card V - S.card) := by
  rw [characteristic,← Matrix.charpoly_transpose,Matrix.charpoly,Matrix.det_apply']
  apply sum_congr rfl
  intro σ _
  have e (x : V) : (liftNat A)ᵀ.charmatrix (σ x) x =
      -C (A x (σ x) : ℂ) + if σ x = x then X else 0 := by
    rw [charmatrix_apply,diagonal_apply,transpose_apply,lift_entry,sub_eq_add_neg,add_comm]
  simp_rw [e]
  rw [prod_add,mul_sum]
  exact sum_congr rfl fun S _ => cycle_term A σ S

theorem cycle_coefficient (A : Matrix V V ℕ) {k : ℕ} (le : k ≤ Fintype.card V) :
    (characteristic A).coeff (Fintype.card V - k) =
      ∑ S ∈ powersetCard k univ, ∑ σ : Perm V, cycleWeight A S σ := by
  rw [cycle_expansion,Polynomial.finset_sum_coeff,sum_comm (s := powersetCard k univ)]
  refine sum_congr rfl fun σ _ => ?_
  rw [Polynomial.finset_sum_coeff,powersetCard_eq_filter,sum_filter]
  apply sum_congr rfl
  intro S _
  rw [coeff_C_mul_X_pow]
  have := card_le_univ S
  simp only [show Fintype.card V-k = Fintype.card V-S.card ↔ S.card = k by omega]

end
end Xu.Spectrum
