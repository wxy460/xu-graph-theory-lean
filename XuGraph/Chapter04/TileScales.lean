import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Xu.Sprague

def sides : ℕ → ℕ × ℕ
  | 0 => (820,504)
  | n+1 => ((sides n).1 + (sides n).2,(sides n).1)

def W (i : ℕ) := (sides i).1
def H (i : ℕ) := (sides i).2

@[simp] theorem W_zero : W 0 = 820 := rfl
@[simp] theorem H_zero : H 0 = 504 := rfl
@[simp] theorem H_succ (n : ℕ) : H (n+1) = W n := rfl
theorem W_succ (n : ℕ) : W (n+1) = W n + H n := rfl
theorem next (n : ℕ) : W (n+2) = W (n+1) + W n := rfl

theorem limits (n : ℕ) : 0 < H n ∧ H n < W n := by
  induction n with
  | zero => decide
  | succ n ih => rw [W_succ,H_succ];omega

theorem W_pos (n : ℕ) : 0 < W n := (limits n).1.trans (limits n).2

theorem growth : StrictMono W := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [W_succ]
  exact Nat.lt_add_of_pos_right (limits _).1

theorem gap (i k : ℕ) : (k+1) * W i ≤ W (i+k+1) := by
  induction k with
  | zero => simpa using (growth (Nat.lt_succ_self i)).le
  | succ k ih =>
    rw [← Nat.add_assoc,next,Nat.add_mul,one_mul]
    exact add_le_add ih (growth.monotone (Nat.le_add_right _ _))

theorem ratios (d : ℕ) : W (d+1+1) * W 0 > W (d+1) * W 1 := by
  induction d using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more d a b =>
    have e := add_lt_add b a
    rw [← add_mul,← add_mul] at e
    exact e

theorem bounds (i d : ℕ) : W d * W i ≤ W (i+d) * 820 ∧ W (i+d) * 1324 ≤ W (d+1) * W i := by
  have a : W d * W 1 ≤ W (d+1) * W 0 := by
    cases d with
    | zero => decide
    | succ d => exact (ratios d).le
  induction i using Nat.twoStepInduction with
  | zero => rw [zero_add];exact ⟨le_rfl,a⟩
  | one => rw [add_comm 1 d];exact ⟨a,le_rfl⟩
  | more i u v =>
    rw [show i+1+d = i+d+1 by omega] at v
    rw [show i+2+d = i+d+2 by omega]
    rw [next i,next (i+d),mul_add,add_mul,add_mul,mul_add]
    exact ⟨add_le_add v.1 u.1,add_le_add v.2 u.2⟩

theorem successive (i j : ℕ) (h : W (i+1) * W j = W (j+1) * W i) : i = j := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j => exact ((ratios j).ne ((Nat.mul_comm _ _).trans h)).elim
  | succ i ih =>
    cases j with
    | zero => exact ((ratios i).ne ((Nat.mul_comm _ _).trans h.symm)).elim
    | succ j =>
      rw [next,next,add_mul,add_mul] at h
      apply congrArg Nat.succ
      apply ih
      rw [mul_comm (W (_+1)),mul_comm (W (j+1))]
      rw [mul_comm (W (i+1)) (W (j+1))] at h
      omega

theorem ratio_order {i j : ℕ} (h : W (i+1) * W j < W (j+1) * W i) (k : ℕ) :
    W (i+k+1) * W j < W (j+k+1) * W i := by
  induction k using Nat.twoStepInduction with
  | zero => exact h
  | one =>
    rw [next,next,add_mul,add_mul,Nat.mul_comm (W i) (W j)]
    exact Nat.add_lt_add_right h _
  | more k u v =>
    have r (n : ℕ) : W (n+(k+2)+1) = W (n+(k+1)+1) + W (n+k+1) := next (n+k+1)
    rw [r,r,add_mul,add_mul]
    exact add_lt_add v u

theorem ratio_unique {i j : ℕ} (k : ℕ)
    (h : W (i+k+1) * W j = W (j+k+1) * W i) : i = j := by
  rcases lt_trichotomy (W (i+1)*W j) (W (j+1)*W i) with a|a|a
  · exact ((ratio_order a k).ne h).elim
  · exact successive i j a
  exact ((ratio_order a k).ne h.symm).elim

end Xu.Sprague
