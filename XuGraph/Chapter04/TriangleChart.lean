import XuGraph.Chapter04.SliceRay
import Mathlib.Data.Fintype.Order

namespace Xu.Dissection.Tris
open Set
noncomputable section

structure Tri where
  up : Bool
  a : ℝ
  b : ℝ
  size : ℝ

namespace Tri
variable (u : Tri)

def hit (x y : ℝ) :=
  if u.up then u.a ≤ x ∧ u.b ≤ y ∧ x+y ≤ u.a+u.b+u.size
  else x ≤ u.a ∧ y ≤ u.b ∧ u.a+u.b-u.size ≤ x+y

def inner (x y : ℝ) :=
  if u.up then u.a < x ∧ u.b < y ∧ x+y < u.a+u.b+u.size
  else x < u.a ∧ y < u.b ∧ u.a+u.b-u.size < x+y

theorem closed_hit {f g : ℝ → ℝ} (cf : Continuous f) (cg : Continuous g) :
    IsClosed {z | u.hit (f z) (g z)} := by
  unfold hit
  cases u.up <;> simp only [Bool.false_eq_true,↓reduceIte,setOf_and] <;>
    exact IsClosed.inter (isClosed_le (by fun_prop) (by fun_prop))
      (IsClosed.inter (isClosed_le (by fun_prop) (by fun_prop))
        (isClosed_le (by fun_prop) (by fun_prop)))

def flip (s : ℝ) : Tri :=
  ⟨!u.up,s-u.a,u.a+u.b-s+(if u.up then u.size else -u.size),u.size⟩

def turn (s : ℝ) : Tri :=
  ⟨u.up,u.b,s-u.a-u.b-(if u.up then u.size else -u.size),u.size⟩

theorem flip_hit (s x y) : (u.flip s).hit x y ↔ u.hit (s-x) (x+y) := by
  unfold hit flip
  cases u.up <;> simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte] <;>
    constructor <;> rintro ⟨h,k,l⟩ <;> exact ⟨by linarith,by linarith,by linarith⟩

theorem flip_inner (s x y) : (u.flip s).inner x y ↔ u.inner (s-x) (x+y) := by
  unfold inner flip
  cases u.up <;> simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte] <;>
    constructor <;> rintro ⟨h,k,l⟩ <;> exact ⟨by linarith,by linarith,by linarith⟩

theorem turn_hit (s x y) : (u.turn s).hit x y ↔ u.hit (s-x-y) x := by
  unfold hit turn
  cases u.up <;> simp only [Bool.false_eq_true,↓reduceIte] <;>
    constructor <;> rintro ⟨h,k,l⟩ <;> exact ⟨by linarith,by linarith,by linarith⟩

theorem turn_inner (s x y) : (u.turn s).inner x y ↔ u.inner (s-x-y) x := by
  unfold inner turn
  cases u.up <;> simp only [Bool.false_eq_true,↓reduceIte] <;>
    constructor <;> rintro ⟨h,k,l⟩ <;> exact ⟨by linarith,by linarith,by linarith⟩

end Tri
variable {E : Type*} {t : E → Tri}

def present (t : E → Tri) (x y : ℝ) := ∃ i, (t i).hit x y
def clear (t : E → Tri) (x y : ℝ) := ∀ i, ¬(t i).inner x y

structure Grid (t : E → Tri) : Prop where
  positive : ∀ i, 0 < (t i).size
  unique : Function.Injective fun i => (t i).size
  separate : ∀ i j x y, (t i).hit x y → (t j).inner x y → i = j
  mid : ∀ x y z w, present t x y → present t z w → present t ((x+z)/2) ((y+w)/2)

theorem Grid.boundary (h : Grid t) {i x y} (p : (t i).hit x y)
    (q : ¬(t i).inner x y) : clear t x y :=
  fun j r => q (h.separate i j x y p r ▸ r)

def flip (t : E → Tri) (s : ℝ) := fun i => (t i).flip s
def turn (t : E → Tri) (s : ℝ) := fun i => (t i).turn s

theorem flip_present (s x y) : present (flip t s) x y ↔ present t (s-x) (x+y) :=
  exists_congr fun i => (t i).flip_hit _ _ _

theorem turn_present (s x y) : present (turn t s) x y ↔ present t (s-x-y) x :=
  exists_congr fun i => (t i).turn_hit _ _ _

theorem flip_clear (s x y) : clear (flip t s) x y ↔ clear t (s-x) (x+y) :=
  forall_congr' fun i => not_congr ((t i).flip_inner _ _ _)

theorem turn_clear (s x y) : clear (turn t s) x y ↔ clear t (s-x-y) x :=
  forall_congr' fun i => not_congr ((t i).turn_inner _ _ _)

theorem Grid.flip_grid (h : Grid t) (s) : Grid (flip t s) := by
  refine ⟨h.positive,h.unique,fun i j x y p q =>
    h.separate i j _ _ (((t i).flip_hit s x y).mp p) (((t j).flip_inner s x y).mp q),?_⟩
  intro x y z w a b
  rw [flip_present,show s-(x+z)/2 = (s-x+(s-z))/2 by ring,
    show (x+z)/2+(y+w)/2 = (x+y+(z+w))/2 by ring]
  exact h.mid _ _ _ _ ((flip_present _ _ _).mp a) ((flip_present _ _ _).mp b)

theorem Grid.turn_grid (h : Grid t) (s) : Grid (turn t s) := by
  refine ⟨h.positive,h.unique,fun i j x y p q =>
    h.separate i j _ _ (((t i).turn_hit s x y).mp p) (((t j).turn_inner s x y).mp q),?_⟩
  intro x y z w a b
  rw [turn_present,show s-(x+z)/2-(y+w)/2 = (s-x-y+(s-z-w))/2 by ring]
  exact h.mid _ _ _ _ ((turn_present _ _ _).mp a) ((turn_present _ _ _).mp b)

end
end Xu.Dissection.Tris
