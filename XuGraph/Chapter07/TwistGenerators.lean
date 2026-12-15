import XuGraph.Chapter07.GroupProduct
import XuGraph.Chapter07.CayleyUndirected

namespace Xu
open Finset SemidirectProduct
open scoped Classical
noncomputable section

namespace Cayley.Twist
variable {A B C : Type*} [Group A] [Group B] [Group C] {n : ℕ}

variable {φ : B →* MulAut A} {S : Finset A} {T : Finset B} {x : A}

def steps (φ : B →* MulAut A) (x : A) (T : Finset B) : Finset (A ⋊[φ] B) :=
  insert (inl x) (T.image inr)

theorem step_spec (z : A ⋊[φ] B) :
    z ∈ steps φ x T ↔ z = inl x ∨ ∃ d ∈ T, inr d = z := by
  rw [steps, mem_insert, mem_image]

theorem left_mem (φ : B →* MulAut A) (x : A) (T : Finset B) :
    inl x ∈ steps φ x T := (step_spec _).mpr (.inl rfl)

theorem right_mem (φ : B →* MulAut A) (x : A) {d : B} (h : d ∈ T) :
    inr d ∈ steps φ x T := (step_spec _).mpr (.inr ⟨d,h,rfl⟩)

theorem excludes_one (φ : B →* MulAut A) (hx : x ≠ 1) (ht : 1 ∉ T) :
    1 ∉ steps φ x T := by
  intro h
  rcases (step_spec _).mp h with h | ⟨d,hd,r⟩
  · exact hx (congrArg SemidirectProduct.left h.symm)
  · exact ht ((show d = 1 from congrArg SemidirectProduct.right r) ▸ hd)

theorem step_count (φ : B →* MulAut A) (hx : x ≠ 1) (T : Finset B) :
    (steps φ x T).card = T.card + 1 := by
  have r : inl x ∉ T.image (inr : B →* A ⋊[φ] B) := by
    intro t
    obtain ⟨d,_,e⟩ := mem_image.mp t
    exact hx (congrArg SemidirectProduct.left e.symm)
  rw [steps, card_insert_of_notMem r, card_image_of_injective _ inr_injective]

theorem whole_image {U : Finset B} (g : Generates U) (H : Subgroup C) (f : B →* C)
    (h : ∀ b ∈ U, f b ∈ H) (b : B) : f b ∈ H := by
  have t : Subgroup.closure (U : Set B) ≤ H.comap f :=
    (Subgroup.closure_le _).mpr fun _ j => h _ j
  rw [show Subgroup.closure (U : Set B) = ⊤ from g] at t
  exact t (Subgroup.mem_top b)

theorem conjugate (φ : B →* MulAut A) (x : A) (b : B) :
    pair φ (φ b x) 1 = pair φ 1 b * pair φ x 1 * pair φ 1 b⁻¹ := inl_aut _ _

theorem generate (span : Generates S) (moves : Generates T)
    (reach : (S : Set A) ⊆ orbit φ x) : Generates (steps φ x T) := by
  let H := Subgroup.closure (↑(steps φ x T) : Set (A ⋊[φ] B))
  have r (b : B) : inr b ∈ H := whole_image moves H inr
    (fun _ h => Subgroup.subset_closure (right_mem φ x h)) b
  have l (a : A) : inl a ∈ H := by
    apply whole_image span H inl _ a
    intro c h
    obtain ⟨b,rfl⟩ := reach h
    change inl (φ b x) ∈ H
    rw [inl_aut]
    exact H.mul_mem (H.mul_mem (r b) (Subgroup.subset_closure (left_mem φ x T))) (r b⁻¹)
  refine top_unique fun z _ => ?_
  rw [← inl_left_mul_inr_right z]
  exact H.mul_mem (l _) (r _)

theorem full_steps (span : Generates S) (moves : Generates T)
    (reach : (S : Set A) = orbit φ x) : Generates (steps φ x T) :=
  generate span moves reach.subset

end Cayley.Twist

end
end Xu
