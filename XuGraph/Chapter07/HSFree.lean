import XuGraph.Chapter07.HSNormal
import Mathlib.GroupTheory.Sylow

namespace Xu
open Finset Equiv
open scoped Classical
noncomputable section

namespace HigmanSims

variable {K : Team} {p g : Perm V} {x y : V}

theorem two_fixed :
    ∀ z : V, z = 1 ∨ z = 23 → ∀ v : V,
      (∀ i : Tag, i.val < 8 → applyTo i 0 = 0 → applyTo i z = z → applyTo i v = v) →
      v = 0 ∨ v = z := by decide +kernel

def Free (K : Team) := ∀ g ∈ K, g 0 = 0 → g = 1

theorem commutes (a : Stable K) (f : Free K) (j : g ∈ K) (t : p ∈ simple)
    (b : p 0 = 0) (c : p (g 0) = g 0) : p * g = g * p := by
  have h : g⁻¹ * (p*g*p⁻¹) ∈ K := K.mul_mem (K.inv_mem j) (a _ t _ j)
  have u : p⁻¹ 0 = 0 := Perm.inv_eq_iff_eq.mpr b.symm
  have e := f _ h (by simp only [Perm.mul_apply,u,c];exact g.symm_apply_apply _)
  exact mul_inv_eq_iff_eq_mul.mp (inv_mul_eq_one.mp e).symm

theorem returns (a : Stable K) (f : Free K) (j : g ∈ K) (d : g 0 = 1 ∨ g 0 = 23) :
    g ^ 2 = 1 := by
  have h : g (g 0) = 0 ∨ g (g 0) = g 0 := by
    apply two_fixed (g 0) d
    intro i k b c
    have e := commutes a f j (contains i k) b c
    change gen i (g (g 0)) = _
    rw [← Perm.mul_apply,e,Perm.mul_apply,show gen i (g 0) = g 0 from c]
  rcases h with h|h
  · exact f _ (K.pow_mem j _) (by rw [sq];exact h)
  rw [f _ j (g.injective h),one_pow]

theorem all_square (a : Stable K) (f : Free K) (j : g ∈ K) : g ^ 2 = 1 := by
  by_cases n : g 0 = 0
  · rw [f _ j n,one_pow]
  obtain ⟨p,k,b,c⟩ := pair 0 (g 0) (Ne.symm n)
  have e : p⁻¹ 0 = 0 := Perm.inv_eq_iff_eq.mpr b.symm
  have t := returns a f (a _ k _ j) (by simp only [Perm.mul_apply,e];exact c)
  have y := (map_pow (MulAut.conj p) g 2).trans t
  exact (MulAut.conj p).injective (y.trans (map_one _).symm)

theorem multiple (a : Stable K) (n : K ≠ ⊥) : 100 ∣ Nat.card K := by
  have e := step K [] 0
  rw [base,transitive a n,card_univ,order] at e
  exact ⟨_,e.symm⟩

theorem fixes (a : Stable K) (n : K ≠ ⊥) : ¬Free K := by
  intro f
  have u : 5 ∣ Nat.card K := dvd_trans (by decide : 5 ∣ 100) (multiple a n)
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨g,h⟩ := exists_prime_orderOf_dvd_card' 5 u
  have b : g ^ 2 = 1 := Subtype.ext (all_square a f g.property)
  have d := orderOf_dvd_of_pow_eq_one b
  rw [h] at d
  exact (by decide : ¬5 ∣ 2) d

end HigmanSims

end
end Xu
