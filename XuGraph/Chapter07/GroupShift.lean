import XuGraph.Chapter07.GroupAction
import XuGraph.Chapter07.CayleyWalk

namespace Xu
open Finset SemidirectProduct
open scoped Classical
noncomputable section

namespace Cayley.Twist
variable {A B C : Type*} [Group A] [Group B] [Group C] {n : ℕ}

open Direct Multiplicative
variable {I : Type*}

def shift (e : B ≃ I) (b : B) : MulAut (I → Z 2) where
  toFun x i := x (e (b⁻¹ * e.symm i))
  invFun x i := x (e (b * e.symm i))
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp
  map_mul' _ _ := rfl

def shifts (e : B ≃ I) : B →* MulAut (I → Z 2) where
  toFun := shift e
  map_one' := by
    apply MulEquiv.ext
    intro x
    funext i
    change x (e ((1 : B)⁻¹ * e.symm i)) = x i
    simp
  map_mul' b c := by
    apply MulEquiv.ext
    intro x
    funext i
    change x (e ((b*c)⁻¹ * e.symm i)) = x (e (c⁻¹ * e.symm (e (b⁻¹ * e.symm i))))
    simp [mul_assoc]

theorem apply_shift (e : B ≃ I) (b : B) (x : I → Z 2) (i : I) :
    shifts e b x i = x (e (b⁻¹ * e.symm i)) := rfl

def bit : Z 2 := ofAdd 1

theorem bit_ne : bit ≠ 1 := by decide +kernel

theorem alternatives (a : Z 2) : a = 1 ∨ a = bit := by
  revert a
  decide +kernel

variable [DecidableEq I]

def axis (i : I) : I → Z 2 := Pi.mulSingle i bit

theorem entries (i j : I) : axis i j = if j = i then bit else 1 := Pi.mulSingle_apply _ _ _

theorem axis_ne (i : I) : axis i ≠ 1 := by
  intro h
  have t := congrFun h i
  rw [entries, if_pos rfl] at t
  exact bit_ne t

theorem distinct : Function.Injective (axis (I := I)) := by
  intro i j h
  by_contra e
  have t := congrFun h i
  rw [entries, if_pos rfl, entries, if_neg e] at t
  exact bit_ne t

theorem shift_axis (e : B ≃ I) (b c : B) : shifts e b (axis (e c)) = axis (e (b*c)) := by
  funext i
  simp only [apply_shift, entries, e.apply_eq_iff_eq, inv_mul_eq_iff_eq_mul,
    Equiv.symm_apply_eq]

theorem at_one (e : B ≃ I) (b : B) : shifts e b (axis (e 1)) = axis (e b) := by
  rw [shift_axis, mul_one]

theorem orbit_axis (e : B ≃ I) : orbit (shifts e) (axis (e 1)) = Set.range axis := by
  ext a
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨e b, (at_one e b).symm⟩
  rintro ⟨i,rfl⟩
  exact ⟨e.symm i,(at_one e (e.symm i)).trans (congrArg axis (e.apply_symm_apply i))⟩

theorem axis_product [Fintype I] (x : I → Z 2) :
    (∏ i, Pi.mulSingle (M := fun _ => Z 2) i (x i)) = x := by
  funext j
  rw [Finset.prod_apply]
  simp only [Pi.mulSingle_apply]
  exact Fintype.prod_ite_eq j x

theorem axis_closure [Fintype I] :
    Subgroup.closure (Set.range (axis (I := I))) = ⊤ := by
  refine top_unique fun x _ => ?_
  rw [← axis_product x]
  apply Subgroup.prod_mem
  intro i _
  rcases alternatives (x i) with h | h
  · rw [h, Pi.mulSingle_one]
    exact Subgroup.one_mem _
  · rw [h]
    exact Subgroup.subset_closure ⟨i,rfl⟩

end Cayley.Twist

end
end Xu
