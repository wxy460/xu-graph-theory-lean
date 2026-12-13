import XuGraph.Chapter07.PointGroup
import XuGraph.Chapter03.Dihedral
import XuGraph.Chapter01.CycleDistance
import Mathlib.GroupTheory.SpecificGroups.Dihedral

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace UGraph.Prism
open DihedralGroup

abbrev ringGroup (n : ℕ) := (cycleGraph (n+2)).pointGroup

def rotate (a : Fin (n+3)) : ringGroup n :=
  ⟨Equiv.addLeft a, fun x y => by simp only [rim_adj,Equiv.coe_addLeft,add_assoc,add_right_inj]⟩

theorem sub_apply (a x : Fin (n+3)) : Equiv.subLeft a x = a-x := rfl

theorem sub_step (a x y : Fin (n+3)) : a-x+1 = a-y ↔ y+1=x := by
  constructor
  · intro e
    apply (Equiv.subLeft a).injective
    simp only [sub_apply]
    rw [← sub_sub,← e,add_sub_cancel_right]
  rintro rfl
  abel

def reflect (a : Fin (n+3)) : ringGroup n :=
  ⟨Equiv.subLeft a, fun x y => by
    simp only [rim_adj,sub_apply,sub_step,or_comm]⟩

theorem all_actions (p : ringGroup n) :
    (∃ a, p = rotate a) ∨ (∃ a, p = reflect a) := by
  have step (i : Fin (n+3)) : p.val i + 1 = p.val (i+1) ∨ p.val (i+1)+1 = p.val i :=
    (rim_adj _ _).mp ((p.property i (i+1)).mp ((rim_adj _ _).mpr (.inl rfl)))
  rcases rotation_or_reflection p.val p.val.injective step with u|u
  · exact .inl ⟨p.val 0,Subtype.ext (Equiv.ext u)⟩
  exact .inr ⟨p.val 0,Subtype.ext (Equiv.ext u)⟩

theorem different (a b : Fin (n+3)) : rotate a ≠ reflect b := by
  intro h
  have eq (x) : a+x = b-x := congrArg (fun p : ringGroup n => p.val x) h
  have r := eq 0
  simp only [add_zero,sub_zero] at r
  apply Wheel.two_ne n a
  rw [eq 1,sub_add_cancel, r]

def act (n : ℕ) : DihedralGroup (n+3) →* ringGroup n where
  toFun
    | r i => rotate ((ZMod.finEquiv _).symm i)
    | sr i => reflect (-((ZMod.finEquiv _).symm i))
  map_one' := by
    rw [one_def]
    apply Subtype.ext;apply Equiv.ext;intro x
    change (ZMod.finEquiv (n+3)).symm 0 + x = x
    simp
  map_mul' i j := by
    cases i <;> cases j <;> apply Subtype.ext <;> apply Equiv.ext <;> intro x <;>
      simp only [r_mul_r,r_mul_sr,sr_mul_r,sr_mul_sr,Subgroup.coe_mul,Equiv.Perm.mul_apply,
        rotate,reflect,Equiv.coe_addLeft,sub_apply,map_add,map_sub] <;> abel

theorem faithful (n : ℕ) : Function.Injective (act n) := by
  rintro (i|i) (j|j) e
  · have t := congrArg (fun p : ringGroup n => p.val 0) e
    simp [act,rotate] at t
    rw [t]
  · exact (different _ _ e).elim
  · exact (different _ _ e.symm).elim
  have t := congrArg (fun p : ringGroup n => p.val 0) e
  simp [act,reflect] at t
  rw [t]

theorem full (n : ℕ) : Function.Surjective (act n) := by
  intro p
  rcases all_actions p with ⟨i,rfl⟩|⟨i,rfl⟩
  · exact ⟨r (ZMod.finEquiv _ i),by simp [act]⟩
  exact ⟨sr (ZMod.finEquiv _ (-i)),by simp [act]⟩

def dihedralIso (n : ℕ) : ringGroup n ≃* DihedralGroup (n+3) :=
  (MulEquiv.ofBijective (act n) ⟨faithful n,full n⟩).symm

theorem order_ring (n : ℕ) : Nat.card (ringGroup n) = 2 * (n+3) :=
  (Nat.card_congr (dihedralIso n).toEquiv).trans DihedralGroup.nat_card

end UGraph.Prism

end
end Xu
