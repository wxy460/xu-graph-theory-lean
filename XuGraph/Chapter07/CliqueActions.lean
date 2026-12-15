import XuGraph.Chapter07.CliquePower

namespace Xu
open Finset Cayley
open scoped Classical
noncomputable section

namespace Replacement
namespace Double

variable {V W : Type} {E F : Type*} {G : UGraph V E} {H : UGraph W F}
  {x y z : V} {B : Type} [Group B] {m n : ℕ}

namespace Coordinates
open Multiplicative SemidirectProduct
variable {K : Type} [Field K]

def action (a : Affine K) (x : K) := a.left.toAdd + a.right.val * x

theorem action_label (p : Dart K) (x : K) :
    action (label K p) x = p.base + (p.tip - p.base) * x := rfl

theorem exact_pair (a : Affine K) (x : K) (y : K) :
    action a 0 = x ∧ action a 1 = y ↔ a.left.toAdd = x ∧ a.left.toAdd + a.right.val = y := by
  simp [action]

theorem left (a : Affine K) (p : Dart K) :
    (label K).symm (a * label K p) =
      ⟨action a p.base,action a p.tip,by
        intro e
        exact p.ne (mul_left_cancel₀ a.right.ne_zero (add_left_cancel e))⟩ := by
  apply Dart.ext
  · rfl
  change a.left.toAdd+a.right.val*p.base+(a.right.val*(p.tip-p.base)) =
    a.left.toAdd+a.right.val*p.tip
  ring

theorem permutes (p : Dart K) : Function.Bijective (action (label K p)) := by
  constructor
  · intro x y h
    exact mul_left_cancel₀ (unit p).ne_zero (add_left_cancel h)
  intro y
  refine ⟨(y-p.base)/(p.tip-p.base),?_⟩
  rw [action_label,mul_div_cancel₀ _ (sub_ne_zero.mpr p.ne.symm)]
  simp

theorem unique_match (x y : K) (h : x ≠ y) (i j : K) (d : i ≠ j) :
    ∃! a : Affine K, action a x = i ∧ action a y = j := by
  let p : Dart K := ⟨x,y,h⟩
  let q : Dart K := ⟨i,j,d⟩
  have e (a : Affine K) : action a x = i ∧ action a y = j ↔
      a * label K p = label K q := by
    rw [← (label K).symm.apply_eq_iff_eq,Equiv.symm_apply_apply,left,Dart.ext_iff]
  exact ⟨_,(e (label K q * (label K p)⁻¹)).mpr (inv_mul_cancel_right _ _),
    fun a ha => (eq_mul_inv_iff_mul_eq.mpr ((e a).mp ha))⟩

end Coordinates

end Double

end Replacement

end
end Xu
