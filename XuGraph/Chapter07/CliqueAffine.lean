import XuGraph.Chapter07.CliqueDarts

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

def scale (a : Kˣ) : MulAut (Multiplicative K) where
  toFun x := ofAdd (a.val * x.toAdd)
  invFun x := ofAdd (a⁻¹.val * x.toAdd)
  left_inv x := by simp
  right_inv x := by simp
  map_mul' x y := by simp [mul_add]

def linear (K : Type) [Field K] : Kˣ →* MulAut (Multiplicative K) where
  toFun := scale
  map_one' := by ext x; simp [scale]
  map_mul' a b := by ext x; simp [scale,mul_assoc]

abbrev Affine (K : Type) [Field K] := (Multiplicative K) ⋊[linear K] Kˣ

def unit (p : Dart K) := Units.mk0 (p.tip-p.base) (sub_ne_zero.mpr p.ne.symm)

def label (K : Type) [Field K] : Dart K ≃ Affine K where
  toFun p := ⟨ofAdd p.base,unit p⟩
  invFun g := ⟨g.left.toAdd,g.left.toAdd+g.right.val,
    fun e => g.right.ne_zero (add_left_cancel (e.symm.trans (add_zero _).symm))⟩
  left_inv p := Dart.ext rfl (by simp [unit])
  right_inv g := SemidirectProduct.ext rfl (Units.ext (by simp [unit]))

def exchange (K : Type) [Field K] : Affine K := ⟨ofAdd 1,-1⟩

theorem switch (p : Dart K) : label K p * exchange K = label K (turn p) := by
  apply SemidirectProduct.ext
  · change ofAdd (p.base + (p.tip-p.base)*1) = ofAdd p.tip
    simp
  apply Units.ext
  change (p.tip-p.base)*(-1) = p.base-p.tip
  simp

theorem same (p q : Dart K) :
    ((label K p)⁻¹ * label K q).left = 1 ↔ p.base = q.base := by
  change ((Cayley.Twist.pair (linear K) (ofAdd p.base) (unit p))⁻¹ *
    Cayley.Twist.pair (linear K) (ofAdd q.base) (unit q)).left = 1 ↔ _
  rw [Cayley.Twist.quotient]
  change linear K (unit p)⁻¹ ((ofAdd p.base)⁻¹ * ofAdd q.base) = 1 ↔ _
  rw [Cayley.Twist.one_iff,inv_mul_eq_one,ofAdd.apply_eq_iff_eq]

theorem exchange_ne (K : Type) [Field K] : exchange K ≠ 1 :=
  fun h => one_ne_zero (α := K) (congrArg (fun z : Affine K => z.left.toAdd) h)

def moves (K : Type) [Field K] : Generators (Affine K) where
  carrier := {z | (z.left = 1 ∧ z ≠ 1) ∨ z = exchange K}
  nonempty := ⟨exchange K,.inr rfl⟩
  excludes := by
    rintro (⟨_,h⟩|e)
    · exact h rfl
    exact exchange_ne K e.symm

theorem steps (p q : Dart K) :
    joined p q ↔ (label K p)⁻¹ * label K q ∈ (moves K).carrier := by
  change _ ↔ (((label K p)⁻¹ * label K q).left = 1 ∧
    (label K p)⁻¹ * label K q ≠ 1) ∨ (label K p)⁻¹ * label K q = exchange K
  rw [joined,same,Ne,Ne,inv_mul_eq_one,(label K).apply_eq_iff_eq,inv_mul_eq_iff_eq_mul,
    switch,(label K).apply_eq_iff_eq,eq_comm (a := q)]

def model (K : Type) [Field K] : Model (joined (V := K)) (Affine K) where
  steps := moves K
  label := label K
  step := steps

theorem in_clique (a : Affine K) : (a.left = 1 ∧ a ≠ 1) ↔
    ∃ b : Kˣ, b ≠ 1 ∧ a = inr b := by
  constructor
  · rintro ⟨l,e⟩
    exact ⟨a.right,fun h => e (SemidirectProduct.ext l h),SemidirectProduct.ext l rfl⟩
  rintro ⟨b,h,rfl⟩
  exact ⟨rfl,fun e => h (congrArg SemidirectProduct.right e)⟩

end Coordinates

end Double

end Replacement

end
end Xu
