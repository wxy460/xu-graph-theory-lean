import XuGraph.Chapter04.PackedLayout
import XuGraph.Chapter04.TileCounts

namespace Xu.Tiling.Packed

open Finset
variable {n m i : ℕ} {R : Squared (Fin n)} {S : Squared (Fin n)}

def span (w : ℝ) (t : Tile) :=
  t.side * ((2 * t.left + t.side - w)^2 + (2 * t.top + t.side - w)^2)

def moment (R : Squared (Fin n)) := ∑ j, span R.width (R.tile j)

theorem span_flip (t : Tile) (w : ℝ) : span w t.swap = span w t := by
  simp only [span,Tile.swap]
  ring

theorem span_scale (t u : Tile) (w k : ℝ) (lr ud : Bool)
    (s : u.side = k * t.side)
    (x : u.left = if lr then k*w-k*t.right else k*t.left)
    (y : u.top = if ud then k*w-k*t.bottom else k*t.top) :
    span (k*w) u = k^3 * span w t := by
  cases lr <;> cases ud <;> simp only [span,s,x,y,Tile.right,Tile.bottom,if_true,Bool.false_eq_true,if_false] <;> ring

theorem moment_similar (r : R.IsSquare) (h : R.Similar S) :
    moment S * R.width^3 = moment R * S.width^3 := by
  obtain ⟨k,sw,lr,ud,e,_,a,b,q⟩ := h
  have ht : R.height = R.width := r.symm
  simp only [ht,ite_self] at a b
  have z : moment S = k^3 * moment R := by
    rw [moment,moment,mul_sum,← Equiv.sum_comp e]
    refine sum_congr rfl fun j _ => ?_
    obtain ⟨s,x,y⟩ := q j
    rw [a] at x ⊢
    rw [b] at y
    rw [span_scale _ _ _ _ lr ud s x y]
    split <;> simp [span_flip]
  rw [z,a]
  ring

def natSpan (w : ℕ) (p : Piece) :=
  p.s * (arm (2*p.x+p.s) w + arm (2*p.y+p.s) w)

def norm (P : Template n) := ∑ j, natSpan P.width (P.piece j)

def stamp (P : Template n) := 10^24 * norm P / P.width^3

theorem arm_cast (x w : ℕ) : (arm x w : ℝ) = ((x : ℝ) - w)^2 := by
  unfold arm
  rcases le_total w x with h|h
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_add,Nat.cast_pow,Nat.cast_sub h]
    simp
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_add,Nat.cast_pow,Nat.cast_pow,Nat.cast_sub h]
    simp only [Nat.cast_zero]
    ring

theorem span_cast (w : ℕ) (p : Piece) : (natSpan w p : ℝ) = span w p.tile := by
  simp only [natSpan,Nat.cast_mul,Nat.cast_add,arm_cast,Nat.cast_ofNat,span,Piece.tile]

theorem norm_cast (P : Template n) (h : P.Good) (k : 2 ≤ n) :
    (norm P : ℝ) = moment (P.rectangle h k) := by
  rw [norm,moment,Nat.cast_sum]
  exact sum_congr rfl fun j _ => span_cast _ _
theorem stamp_similar {P Q : Template n} {h : P.Good} {k : Q.Good} {j : 2 ≤ n}
    (a : P.width = P.height) (e : (P.rectangle h j).Similar (Q.rectangle k j)) :
    stamp P = stamp Q := by
  have sq : (P.rectangle h j).IsSquare := congrArg Nat.cast a
  have ee := moment_similar sq e
  rw [← norm_cast,← norm_cast] at ee
  change (norm Q : ℝ) * (P.width : ℝ)^3 = (norm P : ℝ) * (Q.width : ℝ)^3 at ee
  have r : norm Q * P.width^3 = norm P * Q.width^3 := by exact_mod_cast ee
  have wp : 0 < P.width^3 := pow_pos h.1.1.1 _
  have wq : 0 < Q.width^3 := pow_pos k.1.1.1 _
  rw [stamp,stamp,← Nat.mul_div_mul_right _ _ wq,← Nat.mul_div_mul_right (10^24 * norm Q)
    (Q.width^3) wp,mul_assoc (10^24) (norm Q),r,mul_assoc (10^24) (norm P),mul_comm (Q.width^3)]

theorem stamp_eq_score (w i : ℕ) (F : Fin n → Piece) :
    stamp (decoded w i F) = score w (List.ofFn F) i := by
  have l : (List.ofFn F).foldr (fun t z => weight w i t + z) 0 =
      ((List.ofFn F).map (weight w i)).sum := by
    rw [List.sum_eq_foldr,List.foldr_map]
  rw [score,l,List.map_ofFn,List.sum_ofFn]
  simp only [Function.comp_apply,weight,fastSlot_eq]
  rfl

end Xu.Tiling.Packed
