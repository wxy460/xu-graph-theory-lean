import XuGraph.Chapter07.TwistSymmetry
import XuGraph.Chapter07.ReplacementLabels

namespace Xu
open Finset SemidirectProduct
open scoped Classical
noncomputable section

namespace Cayley.Twist
variable {A B C : Type*} [Group A] [Group B] [Group C] {n : ℕ}

variable {φ : B →* MulAut A} {T : Finset B} {x : A}

theorem components {a c : A} {b d : B} :
    pair φ a b = pair φ c d ↔ a = c ∧ b = d :=
  ⟨fun e => ⟨congrArg SemidirectProduct.left e,congrArg SemidirectProduct.right e⟩,
    fun ⟨h,k⟩ => SemidirectProduct.ext h k⟩

theorem quotient (φ : B →* MulAut A) (a c : A) (b d : B) :
    (pair φ a b)⁻¹ * pair φ c d = pair φ (φ b⁻¹ (a⁻¹*c)) (b⁻¹*d) := by
  rw [inverse, product, map_mul]

theorem local_edge (φ : B →* MulAut A) (a c : A) (b d t : B) :
    (pair φ a b)⁻¹ * pair φ c d = inr t ↔ a = c ∧ b⁻¹*d = t := by
  rw [quotient]
  change pair φ _ _ = pair φ 1 t ↔ _
  rw [components, one_iff, inv_mul_eq_one]

theorem horizontal (φ : B →* MulAut A) (x a c : A) (b d : B) :
    (pair φ a b)⁻¹ * pair φ c d = inl x ↔ b = d ∧ a * φ b x = c := by
  rw [quotient]
  change pair φ _ _ = pair φ x 1 ↔ _
  rw [components, inv_mul_eq_one]
  constructor
  · rintro ⟨e,h⟩
    refine ⟨h,?_⟩
    rw [← e, ← acts, mul_inv_cancel, map_one, MulAut.one_apply, mul_inv_cancel_left]
  rintro ⟨e,h⟩
  exact ⟨by rw [← h,inv_mul_cancel_left, undo],e⟩

theorem edge (φ : B →* MulAut A) (x : A) (T : Finset B) (a c : A) (b d : B) :
    (pair φ a b)⁻¹ * pair φ c d ∈ steps φ x T ↔
      (a = c ∧ b⁻¹*d ∈ T) ∨ (b = d ∧ a * φ b x = c) := by
  rw [step_spec, horizontal, or_comm]
  apply or_congr_left
  constructor
  · rintro ⟨t,h,r⟩
    obtain ⟨i,j⟩ := (local_edge _ _ _ _ _ _).mp r.symm
    exact ⟨i,j.symm ▸ h⟩
  rintro ⟨e,h⟩
  exact ⟨_,h,((local_edge _ _ _ _ _ _).mpr ⟨e,rfl⟩).symm⟩

theorem return_step (hx : x = x⁻¹) (φ : B →* MulAut A) (a : A) (b : B) :
    a * φ b x * φ b x = a := by
  exact (congrArg (a * φ b x * ·) ((orbit_involution φ x b).mp hx)).trans
    (mul_inv_cancel_right a _)

theorem same_label (hx : x = x⁻¹) (unique : Function.Injective fun b => φ b x)
    (a c : A) (b d : B) :
    a * φ b x = c ∧ c * φ d x = a ↔ b = d ∧ a * φ b x = c := by
  constructor
  · rintro ⟨rfl,e⟩
    exact ⟨unique (mul_left_cancel ((return_step hx φ a b).trans e.symm)),rfl⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨rfl, return_step hx φ _ _⟩

end Cayley.Twist

end
end Xu
