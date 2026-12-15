import XuGraph.Chapter04.LevelSquare
import XuGraph.Chapter04.LevelMatch

namespace Xu.Tiling.LevelSearch.AxisIndex
open Finset
variable {a b : Bands} {i j k m n c d : ℕ}

def color (w h s : ℕ) :=
  let v := s*2147483648/(w+h)
  (1 <<< ((v*4651)%509)) ||| (1 <<< (509 + (v/509)%503))

def pigment (w h : ℕ) : List (ℤ × ℤ) → ℕ
  | [] => 0
  | x::l => color w h x.2.natAbs ||| pigment w h l

def stamp (a : Bands) :=
  let w := a.width.toNat
  let h := a.height.toNat
  min w h*2147483648/(w+h) + (pigment w h a.intervals <<< 32)

def positive (a : Bands) := 0 < a.width ∧ 0 < a.height

theorem tag_bit (w h k : ℕ) (l : List (ℤ × ℤ)) :
    (pigment w h l).testBit k ↔ ∃ t ∈ l, (color w h t.2.natAbs).testBit k := by
  induction l with
  | nil => simp [pigment]
  | cons t l ih =>
    rw [pigment,Nat.testBit_or,Bool.or_eq_true,ih]
    simp only [List.mem_cons]
    grind

theorem quot {p q r s : ℕ} (v : p*s = r*q) (u : 0 < q) (z : 0 < s) :
    p*2147483648/q = r*2147483648/s := by
  rw [← Nat.mul_div_mul_right _ _ z,← Nat.mul_div_mul_right (r*2147483648) s u]
  rw [Nat.mul_right_comm p,v,Nat.mul_right_comm r,Nat.mul_comm s q]

theorem weight_aux {p q r s x y : ℕ} (g : p*r=q*s) (c : x*s=p*y) (u : 0 < s) :
    x*(r+s) = y*(p+q) := by
  apply Nat.eq_of_mul_eq_mul_right u
  calc
    x*(r+s)*s = x*s*(r+s) := by ac_rfl
    _ = p*y*(r+s) := by rw [c]
    _ = y*(p*r+p*s) := by ring
    _ = y*(p+q)*s := by rw [g];ring

theorem weight (ha : positive a) (hb : positive b) (h : compatible a b) :
    ∀ k, (pigment a.width.toNat a.height.toNat a.intervals).testBit k →
      (pigment b.width.toNat b.height.toNat b.intervals).testBit k := by
  simp only [compatible,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,beq_iff_eq] at h
  intro k t
  obtain ⟨x,xm,xt⟩ := (tag_bit ..).mp t
  obtain ⟨y,ym,e⟩ := h.2 x xm
  refine (tag_bit ..).mpr ⟨y,ym,?_⟩
  have g : a.width.toNat * b.width.toNat = a.height.toNat * b.height.toNat := by
    rw [← Int.toNat_mul ha.1.le hb.1.le,← Int.toNat_mul ha.2.le hb.2.le,h.1]
  have c : x.2.natAbs*b.height.toNat=a.width.toNat*y.2.natAbs := by
    have s := congrArg Int.natAbs e
    rw [Int.natAbs_mul,Int.natAbs_mul] at s
    have := hb.2
    have := ha.1
    rwa [show b.height.toNat = b.height.natAbs by omega,
      show a.width.toNat = a.width.natAbs by omega]
  rw [color] at xt ⊢
  rw [quot (weight_aux g c (by have := hb.2;omega))
    (by have := ha.1;omega) (by have := hb.1;omega)] at xt
  exact xt

theorem signature (ha : positive a) (hb : positive b) (h : compatible a b)
    (t : compatible b a) (u : a.height ≤ a.width) (v : b.width ≤ b.height) : stamp a = stamp b := by
  have r : pigment a.width.toNat a.height.toNat a.intervals =
      pigment b.width.toNat b.height.toNat b.intervals := by
    apply Nat.eq_of_testBit_eq
    intro i
    exact Bool.eq_iff_iff.mpr ⟨weight ha hb h i,weight hb ha t i⟩
  rw [compatible,Bool.and_eq_true,beq_iff_eq] at h
  have g := h.1
  have eq : a.height.toNat * b.height.toNat = a.width.toNat * b.width.toNat := by
    rw [← Int.toNat_mul ha.1.le hb.1.le,← Int.toNat_mul ha.2.le hb.2.le,g]
  have w : a.height.toNat * (b.width.toNat+b.height.toNat) =
      b.width.toNat * (a.width.toNat+a.height.toNat) := by
    rw [Nat.mul_add,Nat.mul_add,eq,Nat.mul_comm b.width.toNat a.width.toNat,
      Nat.mul_comm b.width.toNat a.height.toNat,Nat.add_comm]
  simp only [stamp,min_eq_right (Int.toNat_le_toNat u),min_eq_left (Int.toNat_le_toNat v),r]
  rw [quot w (by have := ha.1;omega) (by have := hb.1;omega)]

end Xu.Tiling.LevelSearch.AxisIndex
