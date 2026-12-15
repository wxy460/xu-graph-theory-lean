import XuGraph.Chapter06.SixFlow

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace ModThree

variable {V : Type*} {S A B : Finset V} {x y z : V}

abbrev R := ZMod 6

def gap (r : R) := min r.val (6-r.val)

def Rising (r : R) := r = 1 ∨ r = 2

instance (r : R) : Decidable (Rising r) := by unfold Rising;infer_instance

@[simp] theorem gap_zero : gap 0 = 0 := by decide

theorem gap_le (r : R) : gap r ≤ 3 := by revert r;decide

theorem gap_pos {r : R} (h : r ≠ 0) : 0 < gap r :=
  (by decide : ∀ r : R, r ≠ 0 → 0 < gap r) _ h

@[simp] theorem gap_neg (r : R) : gap (-r) = gap r := by revert r;decide

theorem gap_step (r : R) : gap (r+1) ≤ gap r+1 ∧ gap (r-1) ≤ gap r+1 :=
  (by decide : ∀ r : R, gap (r+1) ≤ gap r+1 ∧ gap (r-1) ≤ gap r+1) r

theorem gap_parity (r : R) : gap r % 2 = r.val % 2 := by revert r;decide

theorem gap_succ (r : R) : gap (r+1) % 2 = (gap r+1)%2 := by revert r;decide

theorem gap_pred (r : R) : gap (r-1) % 2 = (gap r+1)%2 := by revert r;decide

theorem gap_switch (r : R) : gap (r+3) = 3-gap r := by revert r;decide

theorem gap_lower (r : R) (a : Rising r ∨ r = 3) : gap (r-1)+1 = gap r := by
  revert r;decide

theorem gap_raise (r : R) (a : Rising (-r) ∨ r = 3) : gap (r+1)+1 = gap r := by
  revert r;decide

theorem signs (r : R) (h : r ≠ 0) : Rising r ∨ Rising (-r) ∨ r = 3 := by
  revert r;decide

theorem switch_sign {r : R} (h : Rising r) : Rising (-(r+3)) ∧ ¬Rising (r+3) := by
  revert r;decide

theorem rising_ne {r : R} (h : Rising r) : r ≠ 0 ∧ r ≠ 3 ∧ ¬Rising (-r) := by
  revert r;decide

theorem crowded (n : ℕ) (h : n ≤ 4 + gap (-(n : R))) : n ≤ 5 := by
  have m : n ≤ 7 := h.trans (Nat.add_le_add_left (gap_le _) _)
  interval_cases n <;> revert h <;> decide

theorem adjusted (n : ℕ) (h : n ≤ 5) : n + 1 ≤ 4 + gap (-(n : R)+3) := by
  interval_cases n <;> decide

theorem multiple (d k : ℕ) (h : d % 2 = k % 2) (b : 4+k < d) : 6+k ≤ d := by omega

theorem dense (n : ℕ) (r : R) (p : n%2 = gap r %2) (h : 6 ≤ n) : 4+gap r ≤ n := by
  have := gap_le r
  omega

end ModThree

end
end Xu
