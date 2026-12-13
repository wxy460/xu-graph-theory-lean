import XuGraph.Chapter07.PointGroup
import XuGraph.Chapter01.CycleDistance
import Mathlib.Data.ZMod.Basic

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace DGraph

theorem ring_arc (i j : Fin (n+1)) : (cycleGraph n).Arc i j ↔ i+1 = j := by
  simp [Arc,cycleGraph]

def shift (a : Fin (n+1)) : (cycleGraph n).pointGroup :=
  ⟨Equiv.addLeft a,fun i j => by simp only [ring_arc,Equiv.coe_addLeft,add_assoc,add_right_inj]⟩

theorem shift_only (p : (cycleGraph n).pointGroup) (i : Fin (n+1)) :
    p.val i = p.val 0 + i := by
  induction i using Fin.induction with
  | zero => rw [add_zero]
  | succ i ih =>
    have a : i.castSucc + 1 = i.succ := by
      apply Fin.ext
      rw [Fin.val_add_one,if_neg (Fin.castSucc_lt_last _).ne,Fin.val_succ,Fin.val_castSucc]
    have b := (ring_arc _ _).mp ((p.property _ _).mp ((ring_arc _ _).mpr a))
    rw [← b,ih,add_assoc,a]

def cyclicIso (n : ℕ) :
    (cycleGraph n).pointGroup ≃* Multiplicative (ZMod (n+1)) where
  toFun p := Multiplicative.ofAdd (ZMod.finEquiv _ (p.val 0))
  invFun a := shift ((ZMod.finEquiv _).symm a.toAdd)
  left_inv p := by
    apply Subtype.ext
    ext i : 1
    change (ZMod.finEquiv _).symm (ZMod.finEquiv _ (p.val 0)) + i = p.val i
    rw [RingEquiv.symm_apply_apply,← shift_only]
  right_inv a := by
    change Multiplicative.ofAdd (ZMod.finEquiv _ ((ZMod.finEquiv _).symm a.toAdd + 0)) = a
    simp
  map_mul' p q := by
    change Multiplicative.ofAdd (ZMod.finEquiv _ (p.val (q.val 0))) = _
    rw [shift_only p,map_add]
    rfl

theorem cycle_group_order (n : ℕ) : Nat.card (cycleGraph n).pointGroup = n+1 := by
  rw [Nat.card_congr (cyclicIso n).toEquiv]
  change Nat.card (ZMod (n+1)) = _
  rw [Nat.card_eq_fintype_card,ZMod.card]

end DGraph

end
end Xu
