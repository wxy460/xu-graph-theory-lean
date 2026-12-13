import XuGraph.Chapter04.LineGrid
import XuGraph.Chapter04.TileLines

namespace Xu.Tiling
open Finset LineGrid
noncomputable section
variable {E : Type*} [Fintype E]

omit [Fintype E] in
theorem Tiles.separated {t : E → Tile} {S : Finset E} {l r a b : ℝ}
    (h : Tiles t S l r a b) {i j : E} (m : i ∈ S) (n : j ∈ S) (d : i ≠ j) :
    (t i).right ≤ (t j).left ∨ (t j).right ≤ (t i).left ∨
    (t i).bottom ≤ (t j).top ∨ (t j).bottom ≤ (t i).top := by
  by_contra! e
  have p := (h.fits i m).1
  have q := (h.fits j n).1
  exact d (h.disjoint m n (x := max (t i).left (t j).left) (y := max (t i).top (t j).top)
    ⟨le_max_left _ _,max_lt (lt_add_of_pos_right _ p) e.1,le_max_left _ _,
      max_lt (lt_add_of_pos_right _ p) e.2.2.1⟩
    ⟨le_max_right _ _,max_lt e.2.1 (lt_add_of_pos_right _ q),le_max_right _ _,
      max_lt e.2.2.2 (lt_add_of_pos_right _ q)⟩)

namespace Squared
variable (R : Squared E)

def border : Option E → ℝ
  | none => -1
  | some e => (R.tile e).left

def marker : Option E → ℝ
  | none => -1
  | some e => ((R.tile e).left + (R.tile e).right) / 2

theorem end_bounds (e : Option E) : 0 ≤ R.startX e ∧ R.endX e ≤ R.width := by
  cases e with
  | none => exact ⟨le_rfl,le_rfl⟩
  | some e =>
    obtain ⟨_,a,b,_⟩ := R.tiling.fits e (mem_univ _)
    exact ⟨a,b⟩

theorem border_le (e : Option E) : R.border e ≤ R.startX e := by
  cases e
  · exact neg_nonpos.mpr zero_le_one
  exact le_rfl

theorem marker_inside (e : E) :
    (R.tile e).left < R.marker (some e) ∧ R.marker (some e) < (R.tile e).right := by
  have t : (R.tile e).left < (R.tile e).right := R.x_pos (some e)
  rw [marker]
  constructor <;> linarith

theorem marker_bounds (e : Option E) :
    R.border e ≤ R.marker e ∧ R.marker e ≤ R.endX e := by
  cases e with
  | none => exact ⟨le_rfl,(R.border_le none).trans (R.x_pos none).le⟩
  | some e => exact ⟨(R.marker_inside e).1.le,(R.marker_inside e).2.le⟩

theorem y_bounds (e : Option E) :
    0 ≤ R.ordinate (e,false) ∧ R.ordinate (e,false) < R.ordinate (e,true) ∧
    R.ordinate (e,true) ≤ R.height := by
  cases e with
  | none => exact ⟨le_rfl,R.tiling.tall,le_rfl⟩
  | some e =>
    obtain ⟨p,_,_,a,b⟩ := R.tiling.fits e (mem_univ _)
    exact ⟨a,lt_add_of_pos_right _ p,b⟩

theorem marker_unique {e f : Option E} {y : ℝ} (eq : R.marker e = R.marker f)
    (a : R.ordinate (e,false) < y) (b : y < R.ordinate (e,true))
    (p : R.ordinate (f,false) < y) (q : y < R.ordinate (f,true)) : e = f := by
  have k (i : E) : 0 < R.marker (some i) := (R.end_bounds (some i)).1.trans_lt
    (R.marker_inside i).1
  cases e with
  | none =>
    cases f with
    | none => rfl
    | some f => exact ((k f).not_ge (eq.ge.trans (R.border_le none))).elim
  | some e =>
    cases f with
    | none => exact ((k e).not_ge (eq.le.trans (R.border_le none))).elim
    | some f =>
      have i := R.marker_inside e
      have j := R.marker_inside f
      rw [← eq] at j
      exact congrArg some (R.tiling.disjoint (mem_univ _) (mem_univ _)
        (x := R.marker (some e)) (y := y) ⟨i.1.le,i.2,a.le,b⟩ ⟨j.1.le,j.2,p.le,q⟩)

theorem marker_avoids (e : Option E) (p : Port E)
    (a : R.ordinate (e,false) < R.ordinate p) (b : R.ordinate p < R.ordinate (e,true))
    (l : R.border p.1 ≤ R.marker e) (r : R.marker e ≤ R.endX p.1) : False := by
  obtain ⟨_|j,d⟩ := p
  · cases d
    · exact a.not_ge (R.y_bounds _).1
    exact b.not_ge (R.y_bounds _).2.2
  cases e with
  | none =>
    have n : (0 : ℝ) ≤ -1 := (R.end_bounds (some j)).1.trans l
    norm_num at n
  | some i =>
    have h : (R.tile i).top < (R.tile j).bottom ∧ (R.tile j).top < (R.tile i).bottom := by
      cases d
      · exact ⟨a.trans (R.y_bounds (some j)).2.1,b⟩
      exact ⟨a,((R.y_bounds (some j)).2.1).trans b⟩
    have ne : i ≠ j := by
      rintro rfl
      cases d
      · exact a.ne rfl
      exact b.ne rfl
    rcases R.tiling.separated (mem_univ i) (mem_univ j) ne with t|t|t|t
    · exact (R.marker_inside i).2.not_ge (t.trans l)
    · exact (R.marker_inside i).1.not_ge (r.trans t)
    · exact h.2.not_ge t
    exact h.1.not_ge t

def ticks : Finset ℝ :=
  univ.image R.ordinate ∪ univ.image R.border ∪ univ.image R.endX ∪ univ.image R.marker

theorem tick_y (p) : R.ordinate p ∈ R.ticks := by simp [ticks,mem_image_of_mem _ (mem_univ p)]
theorem tick_l (e) : R.border e ∈ R.ticks := by simp [ticks,mem_image_of_mem _ (mem_univ e)]
theorem tick_m (e) : R.marker e ∈ R.ticks := by simp [ticks,mem_image_of_mem _ (mem_univ e)]

theorem tick_exists : R.ticks.Nonempty := ⟨_,R.tick_l none⟩

abbrev mesh := graph R.tick_exists

def InBar (p : Port E) (a : Node R.ticks) :=
  a.2.val = R.ordinate p ∧ R.border p.1 ≤ a.1.val ∧ a.1.val ≤ R.endX p.1

def InStem (e : Option E) (a : Node R.ticks) :=
  a.1.val = R.marker e ∧ R.ordinate (e,false) < a.2.val ∧ a.2.val < R.ordinate (e,true)

def branch (v : R.Line) : Set (Node R.ticks) :=
  {a | (∃ p, R.lineOf p = v ∧ R.InBar p a) ∨
    ∃ e, R.lineOf (e,false) = v ∧ R.InStem e a}

end Squared
end
end Xu.Tiling
