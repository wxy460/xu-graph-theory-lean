import XuGraph.Chapter04.LevelMatch
import XuGraph.Chapter04.TileInside

namespace Xu.Tiling
open Finset LevelSearch
structure Template (n : ℕ) where
  width : ℕ
  height : ℕ
  piece : Fin n → Piece

structure Motion where
  swap : Bool
  lr : Bool
  ud : Bool

namespace Template

variable {n m : ℕ} {a b : Bands} {d e : ℝ} {I : Type} [Fintype I] {R : Squared I}
    {P : Template n} {f : Motion}

def Good (P : Template n) :=
  Certificate P.piece P.width P.height ∧ DistinctSizes P.piece ∧
    GridBoxes P.piece P.width P.height

def rectangle (P : Template n) (h : P.Good) (k : 2 ≤ n) : Squared (Fin n) :=
  fromGrid P.piece P.width P.height (by simpa using k) h.1

theorem certified (h : P.Good) (k : 2 ≤ n) :
    (P.rectangle h k).Perfect ∧ (P.rectangle h k).Simple :=
  ⟨grid_perfect _ _ _ _ _ h.2.1,(grid_iff_boxes _ _ _ _ _).mpr h.2.2⟩

def places (P : Template n) (f : Motion) (u v : ℤ × ℤ) (i : Fin n) :=
  let x := if f.swap then u.1 else v.1
  let y := if f.swap then v.1 else u.1
  let s := u.2
  ((P.piece i).s : ℤ) == s &&
    ((P.piece i).x : ℤ) == (if f.lr then (P.width : ℤ) - (x+s) else x) &&
    ((P.piece i).y : ℤ) == (if f.ud then (P.height : ℤ) - (y+s) else y)

def covers (P : Template n) (f : Motion) (a b : Bands) :=
  a.width == b.height &&
    (P.width : ℤ) == (if f.swap then a.height else a.width) &&
    (P.height : ℤ) == (if f.swap then a.width else a.height) &&
    a.intervals.all fun i => b.intervals.all fun j =>
      i.2 != j.2 || (List.finRange n).any (places P f i j)

def refineAt (f : Motion) (P : Template n) (d : ℝ) (t : Tile) (i : Fin n) :=
  let r := if f.swap then t.swap else t
  let q := (P.piece i).tile
  q.side = d⁻¹ * r.side ∧
    q.left = (if f.lr then P.width - d⁻¹ * r.right else d⁻¹ * r.left) ∧
    q.top = (if f.ud then P.height - d⁻¹ * r.bottom else d⁻¹ * r.top)

theorem placed {u v : ℤ × ℤ} {i : Fin n} {t : Tile} (h : places P f u v i)
    (k : 0 < d) (x : t.left = d * v.1) (y : t.top = d * u.1) (s : t.side = d * u.2) :
    refineAt f P d t i := by
  have X : d⁻¹ * t.left = (v.1 : ℝ) := by rw [x,inv_mul_cancel_left₀ k.ne']
  have Y : d⁻¹ * t.top = (u.1 : ℝ) := by rw [y,inv_mul_cancel_left₀ k.ne']
  have S : d⁻¹ * t.side = (u.2 : ℝ) := by rw [s,inv_mul_cancel_left₀ k.ne']
  simp only [places,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨hs,hx⟩,hy⟩ := h
  have g := congrArg (Int.cast (R := ℝ)) hs
  have l := congrArg (Int.cast (R := ℝ)) hx
  have r := congrArg (Int.cast (R := ℝ)) hy
  obtain ⟨a,b,c⟩ := f
  cases a <;> simp only [refineAt,Tile.swap,Piece.tile,Tile.right,Tile.bottom,mul_add,
    X,Y,S,Int.cast_ite,Int.cast_natCast,Int.cast_add,Int.cast_sub,Bool.false_eq_true,
    if_false,if_true] at g l r ⊢ <;> exact ⟨g,l,r⟩

end Template

end Xu.Tiling
