import XuGraph.Chapter03.EdgeClasses
import Mathlib.GroupTheory.Perm.Cycle.Basic

namespace Xu.FlagCount
open Equiv Finset Module
noncomputable section
variable {A : Type*}

def diff (p : Perm A) : (A → ℚ) →ₗ[ℚ] (A → ℚ) where
  toFun f x := f (p x) - f x
  map_add' f g := by ext; simp only [Pi.add_apply];ring
  map_smul' t f := by ext; simp [mul_sub]

def orbits (p : Perm A) : Setoid A where
  r := p.SameCycle
  iseqv := ⟨Perm.SameCycle.refl p,fun h => h.symm,fun h k => h.trans k⟩

def lift (p : Perm A) : (Quotient (orbits p) → ℚ) →ₗ[ℚ] (diff p).ker where
  toFun f := ⟨fun x => f (Quotient.mk _ x),by
    apply LinearMap.mem_ker.mpr
    ext x
    exact sub_eq_zero.mpr (congrArg f (Quotient.sound
      (show p.SameCycle (p x) x from (Perm.SameCycle.refl p x).apply_left)))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Fintype A]

theorem rank_bound (p : Perm A) {h : ℕ} (positive : 0 < h) (pow : p ^ h = 1) :
    Fintype.card A ≤ h * finrank ℚ (diff p).ker := by
  classical
  letI := Fintype.ofFinite (Quotient (orbits p))
  have u : Function.Injective (lift p) := by
    intro f g eq
    funext y
    exact Quotient.inductionOn y fun x => congrFun (congrArg Subtype.val eq) x
  have a := LinearMap.finrank_le_finrank_of_injective u
  rw [finrank_pi] at a
  let r : Fin h × Quotient (orbits p) → A := fun y => (p ^ y.1.val) y.2.out
  have s : Function.Surjective r := by
    intro x
    let t := Quotient.mk (orbits p) x
    have k : p.SameCycle t.out x := Quotient.exact t.out_eq
    obtain ⟨i,m,e⟩ := k.exists_pow_eq'
    exact ⟨(⟨i,m.trans_le (orderOf_le_of_pow_eq_one positive pow)⟩,t),e⟩
  have b := Fintype.card_le_of_surjective r s
  rw [Fintype.card_prod,Fintype.card_fin] at b
  exact b.trans (Nat.mul_le_mul_left _ a)

def energy (p : Perm A) (f : A → ℚ) := ∑ x, (f (p x) - f x)^2

theorem energy_nonneg (p : Perm A) (f : A → ℚ) : 0 ≤ energy p f :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem energy_eq (p : Perm A) (f : A → ℚ) :
    energy p f = ∑ x, (-2 * f x) * (f (p x) - f x) := by
  have z : ∑ x, (f (p x)^2 - f x^2) = 0 := by
    rw [sum_sub_distrib,Equiv.sum_comp p (fun x => f x ^ 2),sub_self]
  rw [← add_zero (∑ x, (-2 * f x) * (f (p x) - f x)),← z,← sum_add_distrib]
  exact sum_congr rfl fun x _ => by ring

theorem energy_zero {p : Perm A} {f : A → ℚ} (h : energy p f = 0) (x : A) : f (p x) = f x := by
  have a := (sum_eq_zero_iff_of_nonneg (s := univ)
    (f := fun i => (f (p i) - f i)^2) (fun _ _ => sq_nonneg _)).mp h x (mem_univ _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp a)

theorem harmonic (p q r : Perm A) (g : A → ℚ)
    (h : ∀ x, (g (p x) - g x) + (g (q x) - g x) + (g (r x) - g x) = 0) :
    (∀ x, g (p x) = g x) ∧ (∀ x, g (q x) = g x) := by
  have m : energy p g + energy q g + energy r g = 0 := by
    rw [energy_eq,energy_eq,energy_eq,← sum_add_distrib,← sum_add_distrib]
    apply sum_eq_zero
    intro x _
    rw [← mul_add,← mul_add,h,mul_zero]
  have a := energy_nonneg p g
  have b := energy_nonneg q g
  have c := energy_nonneg r g
  exact ⟨energy_zero (by linarith),energy_zero (by linarith)⟩

end
end Xu.FlagCount
