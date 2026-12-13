import XuGraph.Chapter04.TileIntervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

namespace Xu.Tiling
noncomputable section
open Finset

structure Tile where
  left : ℝ
  top : ℝ
  side : ℝ

namespace Tile
variable (t : Tile)

def right := t.left + t.side
def bottom := t.top + t.side
def X := band t.left t.right
def Y := band t.top t.bottom

def Inside (x y : ℝ) := t.left ≤ x ∧ x < t.right ∧ t.top ≤ y ∧ y < t.bottom

def Fits (l r a b : ℝ) :=
  0 < t.side ∧ l ≤ t.left ∧ t.right ≤ r ∧ a ≤ t.top ∧ t.bottom ≤ b

open scoped Classical in
theorem footprint (h : 0 < t.side) (x y : ℝ) :
    t.X x * t.Y y = if t.Inside x y then 1 else 0 := by
  have h₁ : t.left < t.right := lt_add_of_pos_right _ h
  have h₂ : t.top < t.bottom := lt_add_of_pos_right _ h
  rw [X,Y,band_eq h₁.le,band_eq h₂.le]
  simp only [Inside]
  split_ifs <;> first | tauto | norm_num

theorem inside_corner (h : 0 < t.side) : t.Inside t.left t.top :=
  ⟨le_rfl,lt_add_of_pos_right _ h,le_rfl,lt_add_of_pos_right _ h⟩

theorem corner (h : 0 < t.side) : t.X t.left = 1 ∧ t.Y t.top = 1 :=
  ⟨band_in le_rfl (lt_add_of_pos_right _ h),band_in le_rfl (lt_add_of_pos_right _ h)⟩

end Tile
variable {E : Type*} {t : E → Tile} {S : Finset E} {l r a b : ℝ}

def Cover (t : E → Tile) (S : Finset E) (l r a b : ℝ) :=
  ∀ x y, ∑ i ∈ S, (t i).X x * (t i).Y y = band l r x * band a b y

structure Tiles (t : E → Tile) (S : Finset E) (l r a b : ℝ) : Prop where
  wide : l < r
  tall : a < b
  fits : ∀ i ∈ S, (t i).Fits l r a b
  cover : Cover t S l r a b

theorem Tiles.unique (h : Tiles t S l r a b) {x y : ℝ}
    (lx : l ≤ x) (xr : x < r) (ay : a ≤ y) (yb : y < b) :
    ∃! i, i ∈ S ∧ (t i).Inside x y := by
  classical
  have c := h.cover x y
  rw [band_in lx xr,band_in ay yb,mul_one] at c
  let A := S.filter fun i => (t i).Inside x y
  have size : A.card = 1 := by
    have eq : (A.card : ℝ) = 1 := by
      rw [← c,← sum_boole]
      exact sum_congr rfl fun i m => ((t i).footprint (h.fits i m).1 x y).symm
    exact_mod_cast eq
  obtain ⟨i,eq⟩ := card_eq_one.mp size
  refine ⟨i,mem_filter.mp (show i ∈ A by rw [eq];simp),fun j m => ?_⟩
  have mj : j ∈ A := mem_filter.mpr m
  rwa [eq,mem_singleton] at mj

theorem Tiles.disjoint (h : Tiles t S l r a b) {x y : ℝ} {i j : E} (mi : i ∈ S) (mj : j ∈ S)
    (p : (t i).Inside x y) (q : (t j).Inside x y) : i = j := by
  obtain ⟨_,d,e,f,g⟩ := h.fits i mi
  exact (h.unique (d.trans p.1) (p.2.1.trans_le e) (f.trans p.2.2.1) (p.2.2.2.trans_le g)).unique
    ⟨mi,p⟩ ⟨mj,q⟩

theorem Cover.transpose (h : Cover t S l r a b) (y x : ℝ) :
    ∑ i ∈ S, (t i).Y y * (t i).X x = band a b y * band l r x := by
  simpa only [mul_comm] using h x y

theorem Cover.horizontal (h : Cover t S l r a b) (y : ℝ) :
    ∑ i ∈ S, (t i).Y y * (t i).side = band a b y * (r - l) := by
  simpa only [Tile.right,add_sub_cancel_left] using integrate_bands (S := S)
    (l := fun i => (t i).left) (r := fun i => (t i).right)
    (w := fun i => (t i).Y y) (h.transpose y) (fun z => z)

theorem Cover.vertical (h : Cover t S l r a b) (x : ℝ) :
    ∑ i ∈ S, (t i).X x * (t i).side = band l r x * (b - a) := by
  simpa only [Tile.bottom,add_sub_cancel_left] using integrate_bands (S := S)
    (l := fun i => (t i).top) (r := fun i => (t i).bottom)
    (w := fun i => (t i).X x) (h x) (fun z => z)

theorem Cover.area (h : Cover t S l r a b) :
    ∑ i ∈ S, (t i).side ^ 2 = (r - l) * (b - a) := by
  have eq (y : ℝ) : ∑ i ∈ S, (t i).side * band (t i).top (t i).bottom y =
      (r - l) * band a b y := by simpa only [Tile.Y,mul_comm] using h.horizontal y
  simpa only [Tile.bottom,add_sub_cancel_left,pow_two] using integrate_bands eq (fun z => z)

theorem Cover.corners (h : Cover t S l r a b) (x y : ℝ) :
    ∑ i ∈ S, jump (t i).left (t i).right x * jump (t i).top (t i).bottom y =
      jump l r x * jump a b y := by
  apply jump_of_bands
  intro z
  simpa only [mul_comm,Tile.X,Tile.Y] using jump_of_bands (S := S)
    (l := fun i => (t i).left) (r := fun i => (t i).right)
    (w := fun i => (t i).Y z) (h.transpose z) x

theorem of_corners (h : ∀ x y,
    ∑ i ∈ S, jump (t i).left (t i).right x * jump (t i).top (t i).bottom y =
      jump l r x * jump a b y) : Cover t S l r a b := by
  intro x y
  have m (z : ℝ) := bands_of_jumps (h z) y
  have n (z : ℝ) : ∑ i ∈ S, (t i).Y y * jump (t i).left (t i).right z =
      band a b y * jump l r z := by simpa only [Tile.Y,mul_comm] using m z
  simpa only [Tile.X,mul_comm] using bands_of_jumps n x

structure Squared (E : Type*) [Fintype E] where
  width : ℝ
  height : ℝ
  tile : E → Tile
  count : 2 ≤ Fintype.card E
  tiling : Tiles tile univ 0 width 0 height

namespace Squared
variable [Fintype E] (R : Squared E)

def order (_ : Squared E) := Fintype.card E
def Perfect := Function.Injective fun i => (R.tile i).side
def IsSquare := R.width = R.height

def Compound := ∃ S : Finset E, S ⊂ univ ∧ 2 ≤ #S ∧ ∃ l r a b, Tiles R.tile S l r a b

def Simple := ¬ R.Compound

theorem side_pos (i : E) : 0 < (R.tile i).side := (R.tiling.fits i (mem_univ _)).1

theorem area : ∑ i, (R.tile i).side ^ 2 = R.width * R.height := by
  simpa using R.tiling.cover.area

theorem two_simple (m : Fintype.card E = 2) : R.Simple := by
  rintro ⟨S,h,k,_⟩
  have t := card_lt_card h
  rw [card_univ,m] at t
  exact t.not_ge k

end Squared
end
end Xu.Tiling
