import XuGraph.Chapter07.GroupCycle
import XuGraph.Chapter07.GroupProduct

namespace Xu
open Finset SemidirectProduct
open scoped Classical
noncomputable section

namespace Cayley.Twist
variable {A B C : Type*} [Group A] [Group B] [Group C] {n : ℕ}

open Direct Multiplicative
variable [NeZero n]

theorem linear (i : Fin n) (x y : Fin n → Z 2) :
    rotation n (ofAdd i) (x*y) = rotation n (ofAdd i) x * rotation n (ofAdd i) y :=
  map_mul _ _ _

theorem add_steps (i j : Fin n) (x : Fin n → Z 2) :
    rotation n (ofAdd (i+j)) x = rotation n (ofAdd i) (rotation n (ofAdd j) x) :=
  acts _ _ _ _

theorem wrong_sum (i j : Fin n) (x : Fin n → Z 2) :
    printed (ofAdd i) (printed (ofAdd j) x) = printed (ofAdd (i+j+1)) x := by
  change rotation n (ofAdd i.rev) (rotation n (ofAdd j.rev) x) =
    rotation n (ofAdd (i+j+1).rev) x
  rw [← add_steps, rev_index, rev_index, rev_index]
  congr 3
  abel

theorem mismatch (hn : 2 ≤ n) (i j : Fin n) :
    printed (ofAdd i) (printed (ofAdd j) (axis 0)) ≠ printed (ofAdd (i+j)) (axis 0) := by
  rw [wrong_sum, printed_axis, printed_axis]
  intro e
  have r := Fin.rev_involutive.injective (distinct e)
  have z := add_left_cancel (r.trans (add_zero (i+j)).symm)
  have l := congrArg Fin.val z
  rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at l
  omega

theorem bit_product (x y : Fin n → Z 2) (b d : Fin n) :
    pair (rotation n) x (ofAdd b) * pair (rotation n) y (ofAdd d) =
    pair (rotation n) (fun j => x j * y (j - b)) (ofAdd (b+d)) := by
  rw [product]
  exact congrArg (fun z => pair (rotation n) (x*z) (ofAdd (b+d))) (funext (rotated b y))

theorem bit_inverse (x : Fin n → Z 2) (b : Fin n) :
    (pair (rotation n) x (ofAdd b))⁻¹ =
      pair (rotation n) (fun j => x (j+b)) (ofAdd (-b)) := by
  rw [inverse, involutive]
  apply congrArg (fun z => pair (rotation n) z (ofAdd (-b)))
  funext j
  rw [show (ofAdd b)⁻¹ = ofAdd (-b) from rfl, rotated, sub_neg_eq_add]

def indices (p : Bool) (i : Fin n) : Fin n → Fin n :=
  if p then fun j => i.rev + j else fun j => i + j

theorem transfer (p : Bool) (i j : Fin n) :
    (if p then printed (ofAdd i) else rotation n (ofAdd i)) (axis j) = axis (indices p i j) := by
  cases p
  · exact position i j
  · exact position i.rev j

def table (n : ℕ) [NeZero n] (p : Bool) : List (List ℕ) :=
  (List.finRange n).map fun i => (List.finRange n).map fun j => (indices p i j).val

theorem table_entry (p : Bool) (i j : Fin n) :
    ((table n p)[i.val]?).bind (·[j.val]?) = some (indices p i j).val := by
  simp [table,i.isLt,j.isLt]

end Cayley.Twist

end
end Xu
