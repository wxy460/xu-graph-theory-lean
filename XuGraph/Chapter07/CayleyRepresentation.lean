import XuGraph.Chapter07.CayleyColor
import Mathlib.GroupTheory.Perm.Cycle.Type

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k n : ℕ}
  {x y z : V} {e a : E}

namespace Cayley

universe u

structure Model {V : Type*} (R : V → V → Prop) (Γ : Type*) [Group Γ] where
  steps : Generators Γ
  label : V ≃ Γ
  step : ∀ x y, R x y ↔ (label x)⁻¹ * label y ∈ steps.carrier

def HasModel {V : Type u} (R : V → V → Prop) : Prop :=
  ∃ (Γ : Type u) (_ : Group Γ), Nonempty (Model R Γ)

namespace Model

variable {R : V → V → Prop} {Γ : Type*} [Group Γ] (m : Model R Γ)

def act : Γ →* relGroup R where
  toFun g := ⟨m.label.symm.permCongr (phi Γ g),by
    intro x y
    rw [m.step, m.step]
    simp [phi_apply, mul_assoc]⟩
  map_one' := Subtype.ext (map_one (m.label.symm.permCongrHom.toMonoidHom.comp (phi Γ)))
  map_mul' g h := Subtype.ext (map_mul (m.label.symm.permCongrHom.toMonoidHom.comp (phi Γ)) g h)

theorem left (g : Γ) (x : V) : m.label ((m.act g).val x) = g * m.label x :=
  m.label.apply_symm_apply _

def fromVertex (x : V) : Γ ≃ V :=
  (Equiv.mulRight (m.label x)).trans m.label.symm

theorem fromVertex_apply (x : V) (g : Γ) : m.fromVertex x g = (m.act g).val x := rfl

include m in
theorem transitive : PointTransitive R := by
  intro x y
  obtain ⟨g,h⟩ := (m.fromVertex x).surjective y
  exact ⟨m.act g,h⟩

theorem no_fixed {g : Γ} (h : g ≠ 1) (x : V) : (m.act g).val x ≠ x := by
  intro e
  apply h
  exact mul_right_cancel (show g * m.label x = 1 * m.label x by rw [← m.left,e,one_mul])

end Model

theorem even_free {V : Type u} {R : V → V → Prop} [Fintype V]
    (h : HasModel R) (e : 2 ∣ Fintype.card V) :
    ∃ p : relGroup R, p * p = 1 ∧ ∀ x, p.val x ≠ x := by
  obtain ⟨Γ,gr,⟨m⟩⟩ := h
  letI := Fintype.ofEquiv _ m.label
  rw [Fintype.card_congr m.label] at e
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card (G := Γ) 2 e
  refine ⟨m.act g,?_,m.no_fixed ?_⟩
  · rw [← map_mul,← sq,← hg,pow_orderOf_eq_one,map_one]
  rintro rfl
  simp at hg

end Cayley

end
end Xu
