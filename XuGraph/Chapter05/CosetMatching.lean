import XuGraph.Chapter05.Ports
import Mathlib.GroupTheory.Coset.Basic

namespace Xu.CosetMatching
variable {H : Type*} [Group H] (K : Subgroup H)

def left (x : H) : H ⧸ K := ↑x
def right (x : H) : H ⧸ K := ↑(x⁻¹)

theorem size_left (v : H ⧸ K) :
    Nat.card {e : H // left K e = v} = Nat.card K := by
  induction v using QuotientGroup.induction_on with
  | _ g =>
    let e : K ≃ {x : H // left K x = ↑g} := {
      toFun := fun k => ⟨g * k.val,Eq.symm (QuotientGroup.eq.mpr (by simp))⟩
      invFun := fun x => ⟨g⁻¹ * x.val,QuotientGroup.eq.mp x.property.symm⟩
      left_inv := fun _ => Subtype.ext (inv_mul_cancel_left _ _)
      right_inv := fun _ => Subtype.ext (mul_inv_cancel_left _ _)
    }
    exact Nat.card_congr e.symm

theorem size_right (v : H ⧸ K) :
    Nat.card {e : H // right K e = v} = Nat.card K := by
  let e : {x : H // right K x = v} ≃ {x : H // left K x = v} := {
    toFun := fun x => ⟨x.val⁻¹,x.property⟩
    invFun := fun x => ⟨x.val⁻¹,by simpa [right,left] using x.property⟩
    left_inv := fun _ => Subtype.ext (inv_inv _)
    right_inv := fun _ => Subtype.ext (inv_inv _)
  }
  exact (Nat.card_congr e).trans (size_left K v)

theorem common [Finite H] : ∃ S : Set H,
    (∀ a : H, ∃! e, e ∈ S ∧ a⁻¹ * e ∈ K) ∧
    (∀ a : H, ∃! e, e ∈ S ∧ e * a⁻¹ ∈ K) := by
  classical
  letI := Fintype.ofFinite H
  letI := Fintype.ofFinite (H ⧸ K)
  have r := Ports.regular (left K) (right K) (size_left K) (size_right K)
  obtain ⟨S,m⟩ := (Ports.sides (left K) (right K)).regular_perfect Nat.card_pos r
  obtain ⟨l,u⟩ := (Ports.perfect _ _ _).mp m
  refine ⟨S,fun a => ?_,fun a => ?_⟩
  · have eq (e : H) : left K e = left K a ↔ a⁻¹ * e ∈ K := eq_comm.trans QuotientGroup.eq
    simpa only [eq] using l (left K a)
  have eq (e : H) : right K e = right K a ↔ e * a⁻¹ ∈ K := by
    simp only [right,QuotientGroup.eq,inv_inv]
  simpa only [eq] using u (right K a)

end Xu.CosetMatching
