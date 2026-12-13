import XuGraph.Chapter07.CayleyWalk

namespace Xu
open Finset
open scoped Classical
noncomputable section

namespace Cayley
variable {Γ Λ : Type*} [Group Γ] [Group Λ] {x y z : Γ} {S T : Finset Γ} {m n : ℕ}

def color (S : Finset Γ) (e : Γ × S) : S := e.2

theorem color_eq (S : Finset Γ) (e : Γ × S) :
    (color S e).val = ((digraph S).tail e)⁻¹ * (digraph S).head e :=
  (inv_mul_cancel_left _ _).symm

def Preserves (S : Finset Γ) (p : Equiv.Perm Γ) :=
  ∀ x s, s ∈ S → p (x*s) = p x * s

theorem preserves_iff (S : Finset Γ) (p : Equiv.Perm Γ) : Preserves S p ↔
    ∀ x y, (digraph S).Arc x y → (p x)⁻¹ * p y = x⁻¹ * y := by
  constructor
  · intro h x y a
    obtain ⟨s,i,rfl⟩ := (outgoing S x y).mp a
    rw [h _ _ i,inv_mul_cancel_left,inv_mul_cancel_left]
  intro h x s i
  have f := h x (x*s) (right_step x (⟨s,i⟩ : S))
  rw [inv_mul_cancel_left,inv_mul_eq_iff_eq_mul] at f
  exact f

def colorGroup (S : Finset Γ) : Subgroup (Equiv.Perm Γ) where
  carrier := {p | Preserves S p}
  one_mem' := fun _ _ _ => rfl
  mul_mem' {p q} a b x s i := by
    change p (q (x*s)) = p (q x) * s
    rw [b _ _ i,a _ _ i]
  inv_mem' {p} h x s i := by
    apply p.injective
    change p (p.symm (x*s)) = p (p.symm x*s)
    rw [h _ _ i,p.apply_symm_apply,p.apply_symm_apply]

theorem color_le (S : Finset Γ) : colorGroup S ≤ (digraph S).pointGroup := by
  intro p i x y
  rw [arc,arc]
  constructor
  · intro j
    rw [(preserves_iff S p).mp i x y ((arc S x y).mpr j)]
    exact j
  intro j
  have h := (preserves_iff S p⁻¹).mp ((colorGroup S).inv_mem i) _ _
    ((arc S _ _).mpr j)
  change (p.symm (p x))⁻¹ * p.symm (p y) = _ at h
  rw [p.symm_apply_apply,p.symm_apply_apply] at h
  rwa [h]

def asSubgroup (S : Finset Γ) := (colorGroup S).subgroupOf (digraph S).pointGroup

def phi (Γ : Type*) [Group Γ] : Γ →* Equiv.Perm Γ where
  toFun := Equiv.mulLeft
  map_one' := by ext x;exact one_mul x
  map_mul' g h := by ext x;exact mul_assoc g h x

theorem phi_apply (x y : Γ) : phi Γ x y = x*y := rfl

theorem phi_inj (Γ : Type*) [Group Γ] : Function.Injective (phi Γ) := by
  intro a b e
  exact mul_right_cancel (show a * 1 = b * 1 from DFunLike.congr_fun e 1)

def leftGroup (Γ : Type*) [Group Γ] := (phi Γ).range

theorem left_color (S : Finset Γ) : leftGroup Γ ≤ colorGroup S := by
  rintro _ ⟨a,rfl⟩ i s _
  exact (mul_assoc a i s).symm

theorem on_reachable {p : Equiv.Perm Γ} (h : Preserves S p) (q : (digraph S).Reaches 1 x) :
    p x = p 1 * x := by
  induction q with
  | refl => exact (mul_one _).symm
  | @tail u v _ a ih =>
    obtain ⟨s,i,rfl⟩ := (outgoing S _ _).mp a
    rw [h _ _ i,ih,mul_assoc]

theorem color_left [Finite Γ] (g : Generates S) : colorGroup S ≤ leftGroup Γ := by
  intro p h
  exact ⟨p 1,Equiv.ext fun x => (on_reachable h ((strong_iff S).mpr g 1 x)).symm⟩

theorem color_group_eq [Finite Γ] (g : Generates S) : colorGroup S = leftGroup Γ :=
  le_antisymm (color_left g) (left_color S)

def leftIso (Γ : Type*) [Group Γ] : Γ ≃* leftGroup Γ :=
  MulEquiv.ofBijective (phi Γ).rangeRestrict
    ⟨fun _ _ a => phi_inj Γ (congrArg Subtype.val a),(phi Γ).rangeRestrict_surjective⟩

theorem leftIso_apply (g x : Γ) : (leftIso Γ g).val x = g*x := rfl

theorem phi_mul (g h : Γ) : phi Γ (g*h) = phi Γ g * phi Γ h := map_mul _ _ _

def colorIso [Finite Γ] (g : Generates S) : Γ ≃* colorGroup S :=
  (leftIso Γ).trans (MulEquiv.subgroupCongr (color_group_eq g).symm)

def regularSubgroup (S : Finset Γ) := (leftGroup Γ).subgroupOf (digraph S).pointGroup

def regularIso (S : Finset Γ) : Γ ≃* regularSubgroup S :=
  (leftIso Γ).trans (Subgroup.subgroupOfEquivOfLe ((left_color S).trans (color_le S))).symm

theorem unique_move (x y : Γ) : ∃! p : leftGroup Γ, p.val x = y := by
  refine ⟨leftIso Γ (y*x⁻¹),inv_mul_cancel_right y x,?_⟩
  rintro ⟨p,a,rfl⟩ h
  change a * x = y at h
  exact Subtype.ext (congrArg (phi Γ) (eq_mul_inv_iff_mul_eq.mpr h))

end Cayley

end
end Xu
