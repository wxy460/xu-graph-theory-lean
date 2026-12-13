import XuGraph.Chapter07.FlagSeeds
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace Flags
open Sum
variable {R : V → W → Prop}

namespace Quadratic
variable {p : ℕ} [Fact p.Prime]

def sign (b : Bool) : ℤ := if b then 1 else -1

theorem sig_inj : Function.Injective sign := by unfold Function.Injective;decide

theorem sig_unit (b : Bool) : sign b ≠ 0 := by cases b <;> decide

def block (x : ZMod p) (w : ZMod p × Bool) := quadraticChar (ZMod p) (x - w.1) = sign w.2

instance : DecidableRel (block (p := p)) := by intro x y;unfold block;infer_instance

theorem avoids (y : ZMod p) (b : Bool) : ¬block y (y,b) := by
  intro h
  exact sig_unit b (h.symm.trans (quadraticChar_eq_zero_iff.mpr (sub_self _)))

theorem hit (hp : 5 ≤ p) (w : ZMod p × Bool) : ∃ x, block x w := by
  obtain ⟨y,_|_⟩ := w
  · obtain ⟨a,h⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by rw [ZMod.ringChar_zmod_n];omega)
    exact ⟨a+y,by simpa [block,sign] using (quadraticChar_neg_one_iff_not_isSquare.mpr h)⟩
  exact ⟨1+y,by simp [block,sign]⟩

theorem flip_sign {a : ℤ} (b c d : Bool) (h : a * sign b = sign c) :
    a * sign d = sign (Equiv.swap b c d) := by
  revert h
  cases b <;> cases c <;> cases d <;> norm_num [sign] <;> omega

theorem transitive : Transitive (block (p := p)) := by
  rintro x ⟨y,i⟩ u ⟨v,j⟩ h g
  have hx : x ≠ y := by rintro rfl;exact avoids _ _ h
  have hu : u ≠ v := by rintro rfl;exact avoids _ _ g
  let a := (u-v)/(x-y)
  have n : a ≠ 0 := div_ne_zero (sub_ne_zero.mpr hu) (sub_ne_zero.mpr hx)
  let f := (Equiv.mulLeft₀ a n).trans (Equiv.addRight (v-a*y))
  have l : f y = v := by change a*y + (v-a*y) = v;ring
  have r : f x = u := by
    change a*x + (v-a*y) = u
    have e : a * (x-y) = u-v := div_mul_cancel₀ _ (sub_ne_zero.mpr hx)
    linear_combination e
  have d (b c) : quadraticChar (ZMod p) (f b - f c) =
      quadraticChar (ZMod p) a * quadraticChar (ZMod p) (b - c) := by
    rw [← map_mul]
    congr 1
    change a*b + (v-a*y) - (a*c+(v-a*y)) = _
    ring
  change quadraticChar _ (x-y) = sign i at h
  change quadraticChar _ (u-v) = sign j at g
  have s := d x y
  rw [l,r,h,g] at s
  refine ⟨f,Equiv.prodCongr f (Equiv.swap i j),?_,r,by simp [l]⟩
  rintro b ⟨c,t⟩
  change quadraticChar _ (b-c) = sign t ↔ quadraticChar _ (f b - f c) = sign (Equiv.swap i j t)
  rw [d,← flip_sign i j t s.symm,mul_right_inj' (mt quadraticChar_eq_zero_iff.mp n)]

theorem degree (x : ZMod p) : #{w | block x w} = p-1 := by
  have h (y : ZMod p) : ∑ b : Bool, (if block x (y,b) then 1 else 0) =
      if y ≠ x then (1 : ℕ) else 0 := by
    by_cases t : y = x
    · subst y;simp [avoids]
    rcases quadraticChar_dichotomy (sub_ne_zero.mpr (Ne.symm t)) with u|u <;>
      norm_num [Fintype.sum_bool,block,sign,u,t]
  rw [card_filter,Fintype.sum_prod_type]
  simp_rw [h]
  rw [← card_filter,filter_ne',card_erase_of_mem (mem_univ _),card_univ,ZMod.card]

end Quadratic

end Flags

end
end Xu
