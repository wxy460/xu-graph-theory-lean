import Mathlib.GroupTheory.SemidirectProduct
import XuGraph.Chapter07.CayleyBinaryCube

namespace Xu
open Finset SemidirectProduct
open scoped Classical
noncomputable section

namespace Cayley.Twist
variable {A B C : Type*} [Group A] [Group B] [Group C] {n : ℕ}

def Homomorphism (f : A → B) : Prop := ∀ a b, f (a * b) = f a * f b

theorem hom_one {f : A → B} (h : Homomorphism f) : f 1 = 1 := by
  apply mul_left_cancel (a := f 1)
  rw [← h, one_mul, mul_one]

theorem hom_inverse {f : A → B} (h : Homomorphism f) (a : A) : f a⁻¹ = (f a)⁻¹ := by
  apply mul_left_cancel (a := f a)
  rw [← h, mul_inv_cancel, hom_one h, mul_inv_cancel]

def bundle {f : A → B} (h : Homomorphism f) : A →* B where
  toFun := f
  map_one' := hom_one h
  map_mul' := h

theorem preserves (f : A →* B) : Homomorphism f := map_mul f

abbrev Action (B A : Type*) [Group B] [Group A] := B →* MulAut A

theorem acts (φ : B →* MulAut A) (b c : B) (a : A) :
    φ (b*c) a = φ b (φ c a) := by rw [map_mul]; rfl

def orbit (φ : B →* MulAut A) (a : A) : Set A := Set.range fun b => φ b a

theorem self_mem (φ : B →* MulAut A) (a : A) : a ∈ orbit φ a :=
  ⟨1, by simp⟩

theorem same_orbit (φ : B →* MulAut A) (a : A) (b : B) :
    orbit φ (φ b a) = orbit φ a := by
  ext y
  constructor
  · rintro ⟨c,rfl⟩
    exact ⟨c*b, acts φ c b a⟩
  rintro ⟨c,rfl⟩
  exact ⟨c*b⁻¹, by change φ (c*b⁻¹) (φ b a) = φ c a; rw [← acts, inv_mul_cancel_right]⟩

theorem one_iff (φ : B →* MulAut A) (a : A) (b : B) : φ b a = 1 ↔ a = 1 := by
  conv_lhs => rw [← (hom_one (preserves (φ b).toMonoidHom) : φ b 1 = 1)]
  exact (φ b).injective.eq_iff

theorem undo (φ : B →* MulAut A) (b : B) (a : A) : φ b⁻¹ (φ b a) = a := by
  rw [← acts, inv_mul_cancel, map_one, MulAut.one_apply]

end Cayley.Twist

end
end Xu
