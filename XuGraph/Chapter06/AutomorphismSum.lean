import XuGraph.Chapter06.SmallSupport
import Mathlib.Order.Interval.Finset.Nat

namespace Xu.UGraph
namespace DegreeRace
open Finset Equiv
open scoped Classical
variable {V E : Type*} [Fintype E] [DecidableEq E] {p : Perm E}
  {A S T : Finset E} {U W : Finset (Finset E)} {m n L q : ℕ}

variable [Fintype V] [DecidableEq V] {ρ : Perm V → Perm E}

theorem slice (b : 512*L+16 ≤ q) (v : Fintype.card V ≤ 8*q)
    (moves : ∀ π, 3*(q*(moved π).card) ≤ (moved (ρ π)).card)
    (B : Finset (Perm V)) (h : ∀ π ∈ B, (moved π).card = m) (z : 0 < m) :
    L * Fintype.card V * (∑ π ∈ B, (fixed (ρ π)).card) ≤ Fintype.card (Finset E) := by
  have a := supports B h
  have e := le_trans (Nat.mul_le_mul_left (L*Fintype.card V) a) (suppress b v z)
  have w : (∑ π ∈ B, (fixed (ρ π)).card) * 2^(q*m) ≤ B.card*Fintype.card (Finset E) := by
    rw [sum_mul]
    refine le_trans (sum_le_sum (g := fun _ => Fintype.card (Finset E)) ?_) (by simp)
    intro π u
    rw [← h π u]
    exact fixed_bound (moves π)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^(q*m) by positivity)
  calc
    _ = L * Fintype.card V * ((∑ π ∈ B, (fixed (ρ π)).card) * 2^(q*m)) := by rw [mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ w
    _ = Fintype.card (Finset E) * (L*Fintype.card V * B.card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ e

noncomputable def extra (ρ : Perm V → Perm E) :=
  ∑ π ∈ univ.erase 1, (fixed (ρ π)).card

theorem saving (b : 512*L+16 ≤ q) (v : Fintype.card V ≤ 8*q)
    (p : 0 < Fintype.card V)
    (moves : ∀ π, 3*(q*(moved π).card) ≤ (moved (ρ π)).card) :
    L * extra ρ ≤ Fintype.card (Finset E) := by
  let R := Icc 1 (Fintype.card V)
  let P := (univ : Finset (Perm V)).erase 1
  have maps (π : Perm V) (i : π ∈ P) : (moved π).card ∈ R := by
    refine mem_Icc.mpr ⟨card_pos.mpr ?_,card_le_univ _⟩
    by_contra t
    apply (mem_erase.mp i).1
    exact Perm.ext fun x => Classical.byContradiction fun g => t ⟨x,mem_moved.mpr g⟩
  apply Nat.le_of_mul_le_mul_left _ p
  unfold extra
  rw [← sum_fiberwise_of_maps_to (g := fun π => (moved π).card) maps,
    ← mul_assoc,mul_comm _ L,mul_sum]
  refine le_trans (sum_le_sum (g := fun _ => Fintype.card (Finset E)) ?_) ?_
  · intro m l
    exact slice b v moves _ (fun _ r => (mem_filter.mp r).2) (mem_Icc.mp l).1
  simp [R]

end DegreeRace

end Xu.UGraph
