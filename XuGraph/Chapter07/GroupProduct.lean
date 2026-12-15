import XuGraph.Chapter07.GroupAction

namespace Xu
open Finset SemidirectProduct
open scoped Classical
noncomputable section

namespace Cayley.Twist
variable {A B C : Type*} [Group A] [Group B] [Group C] {n : ℕ}

abbrev Outer (φ : Action B A) := A ⋊[φ] B

def pair (φ : B →* MulAut A) (a : A) (b : B) : A ⋊[φ] B := ⟨a,b⟩

theorem product (φ : B →* MulAut A) (a c : A) (b d : B) :
    pair φ a b * pair φ c d = pair φ (a * φ b c) (b * d) := rfl

theorem neutral (φ : B →* MulAut A) : (1 : A ⋊[φ] B) = pair φ 1 1 := rfl

theorem associate (φ : B →* MulAut A) (x y z : A ⋊[φ] B) :
    x * y * z = x * (y * z) := by
  apply SemidirectProduct.ext
  · rw [mul_left, mul_left, mul_left, mul_left, mul_right, acts, map_mul, mul_assoc]
  · simp only [mul_right,mul_assoc]

theorem inverse_right (φ : B →* MulAut A) (a : A) (b : B) :
    pair φ a b * pair φ (φ b⁻¹ a⁻¹) b⁻¹ = 1 := by
  rw [product, ← acts, mul_inv_cancel, map_one, MulAut.one_apply, mul_inv_cancel, neutral]

theorem inverse_left (φ : B →* MulAut A) (a : A) (b : B) :
    pair φ (φ b⁻¹ a⁻¹) b⁻¹ * pair φ a b = 1 := by
  rw [product, ← map_mul, inv_mul_cancel, inv_mul_cancel,
    (one_iff φ _ b⁻¹).mpr rfl, neutral]

theorem inverse (φ : B →* MulAut A) (a : A) (b : B) :
    (pair φ a b)⁻¹ = pair φ (φ b⁻¹ a⁻¹) b⁻¹ :=
  inv_eq_of_mul_eq_one_right (inverse_right φ a b)

theorem exercise {f : A → B} (hf : Homomorphism f) (φ : B →* MulAut A) :
    f 1 = 1 ∧ (∀ a, f a⁻¹ = (f a)⁻¹) ∧
    (∀ a b, φ b a = 1 ↔ a = 1) ∧
    ∀ a b, (pair φ a b)⁻¹ = pair φ (φ b⁻¹ a⁻¹) b⁻¹ :=
  ⟨hom_one hf,hom_inverse hf,one_iff φ,inverse φ⟩

def direct : A ⋊[1] B ≃* A × B := mulEquivProd

theorem direct_formula (a c : A) (b d : B) :
    direct (pair 1 a b * pair 1 c d) = (a*c,b*d) := rfl

theorem sizes [Finite A] [Finite B] (φ : B →* MulAut A) :
    Nat.card (A ⋊[φ] B) = Nat.card A * Nat.card B := by
  rw [Nat.card_congr (equivProd (φ := φ)), Nat.card_prod]

end Cayley.Twist

end
end Xu
