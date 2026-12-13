import XuGraph.Chapter06.DegreeLayers

namespace Xu.UGraph
namespace DegreeRace
open Finset
open scoped Classical
variable {V E : Type*} [Fintype E] [DecidableEq E] {A S T : Finset E}
  {U W : Finset (Finset E)} {a b d n q r t L : ℕ}

theorem scale {x y : ℕ} (p : 0 < x) (h : a*x ≤ b*y)
    (i : d*y ≤ q*x) : d*a ≤ q*b := by
  apply Nat.le_of_mul_le_mul_right _ p
  calc
    d*a*x = d*(a*x) := by ring
    _ ≤ d*(b*y) := Nat.mul_le_mul_left _ h
    _ = b*(d*y) := by ring
    _ ≤ b*(q*x) := Nat.mul_le_mul_left _ i
    _ = q*b*x := by ring

theorem high_ratio (cap : (q+1)*(A.card-b) ≤ q*(b+1)) (t : b ≤ d) :
    (q+1)*(high A (d+1)).card ≤ q*(high A d).card :=
  scale (by omega) (falls _ _) ((Nat.mul_le_mul_left _ (Nat.sub_le_sub_left t _)).trans
    (cap.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ t))))

theorem tail (cap : (q+1)*(A.card-b) ≤ q*(b+1)) (t : b ≤ d) (r : ℕ) :
    (q+r)*(high A (d+r)).card ≤ q*(high A d).card := by
  induction r with
  | zero => simp
  | succ i ih =>
    have u := high_ratio cap (t.trans (show d ≤ d+i by omega))
    have l := Nat.mul_le_mul_left i
      (card_le_card (high_anti A (show d+i ≤ d+i+1 by omega)))
    rw [Nat.add_succ d]
    nlinarith

theorem quadratic_tail (cap : (q+1)*(A.card-b) ≤ q*(b+1)) (r : ℕ) :
    r^2 * (high A (b+r+r)).card ≤ q^2 * Fintype.card (Finset E) := by
  have t : r * (high A (b+r)).card ≤ q*(high A b).card :=
    (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans (tail cap le_rfl r)
  have w : r * (high A (b+r+r)).card ≤ q*(high A (b+r)).card :=
    (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans (tail cap (Nat.le_add_right _ _) r)
  calc
    r^2 * (high A (b+r+r)).card = r*(r*(high A (b+r+r)).card) := by ring
    _ ≤ r*(q*(high A (b+r)).card) := Nat.mul_le_mul_left _ w
    _ = q*(r*(high A (b+r)).card) := by ring
    _ ≤ q*(q*(high A b).card) := Nat.mul_le_mul_left _ t
    _ = q^2*(high A b).card := by ring
    _ ≤ q^2 * Fintype.card (Finset E) := Nat.mul_le_mul_left _ (card_le_univ _)

end DegreeRace

end Xu.UGraph
