import XuGraph.Chapter07.TwistGenerators

namespace Xu
open Finset SemidirectProduct
open scoped Classical
noncomputable section

namespace Cayley.Twist
variable {A B C : Type*} [Group A] [Group B] [Group C] {n : ℕ}

variable {φ : B →* MulAut A} {S : Finset A} {T : Finset B} {x : A}

theorem steps_inverse (φ : B →* MulAut A) (x : A) (T : Finset B) :
    invSet (steps φ x T) = steps φ x⁻¹ (invSet T) := by
  ext z
  rw [mem_invSet,step_spec,step_spec]
  constructor
  · rintro (e | ⟨d,i,r⟩)
    · left
      rw [map_inv, ← e, inv_inv]
    right
    refine ⟨d⁻¹,mem_invSet.mpr (by rwa [inv_inv]),?_⟩
    rw [map_inv,r,inv_inv]
  rintro (e | ⟨d,i,r⟩)
  · left
    rw [e,← map_inv, inv_inv]
  right
  exact ⟨d⁻¹,mem_invSet.mp i,by rw [map_inv,r]⟩

theorem closed_iff (φ : B →* MulAut A) (hx : x ≠ 1) :
    invSet (steps φ x T) = steps φ x T ↔ invSet T = T ∧ x = x⁻¹ := by
  rw [steps_inverse]
  constructor
  · intro h
    have r (d : B) (U : Finset B) (a : A) (ha : a ≠ 1) :
        inr d ∈ steps φ a U ↔ d ∈ U := by
      refine ⟨fun k => ?_,right_mem φ a⟩
      rcases (step_spec _).mp k with e | ⟨b,j,e⟩
      · exact (ha (congrArg SemidirectProduct.left e.symm)).elim
      · exact inr_injective e ▸ j
    constructor
    · ext d
      rw [← r d _ _ (inv_ne_one.mpr hx), h, r d _ _ hx]
    have k := left_mem φ x T
    rw [← h,step_spec] at k
    rcases k with k | ⟨d,_,k⟩
    · exact inl_injective k
    · exact (hx (congrArg SemidirectProduct.left k.symm)).elim
  rintro ⟨h,e⟩
  rw [h,← e]

theorem orbit_involution (φ : B →* MulAut A) (x : A) (b : B) :
    x = x⁻¹ ↔ φ b x = (φ b x)⁻¹ := by
  rw [← map_inv,(φ b).injective.eq_iff]

theorem all_involutions (reach : (S : Set A) = orbit φ x) (hx : x = x⁻¹)
    {a : A} (ha : a ∈ S) : a = a⁻¹ := by
  obtain ⟨b,rfl⟩ := reach.subset ha
  exact (orbit_involution φ x b).mp hx

theorem orbit_closed (reach : (S : Set A) = orbit φ x) (hx : x = x⁻¹) :
    invSet S = S := by
  apply inverse_closed
  intro a ha
  exact (all_involutions reach hx ha) ▸ ha

theorem unique_index [Finite B] (reach : (S : Set A) = orbit φ x)
    (size : S.card = Nat.card B) : Function.Injective (fun b => φ b x) := by
  let f : B → S := fun b => ⟨φ b x, reach.symm.subset ⟨b,rfl⟩⟩
  have surj : Function.Surjective f := by
    intro a
    obtain ⟨b,h⟩ := reach.subset a.2
    exact ⟨b,Subtype.ext h⟩
  have c : Nat.card B = Nat.card S := by simp [size]
  have bij := (Nat.bijective_iff_surjective_and_card f).mpr ⟨surj,c⟩
  exact fun _ _ h => bij.1 (Subtype.ext h)

end Cayley.Twist

end
end Xu
