import XuGraph.Chapter04.SquaredRectangle
import XuGraph.Chapter04.CutValue
import Mathlib.Data.Fintype.Option

namespace Xu.Tiling
open Finset
open scoped Classical
noncomputable section
variable {E V : Type*} [Fintype E]

abbrev Port (E : Type*) := Option E × Bool

namespace Squared
variable (R : Squared E)

def ordinate : Port E → ℝ
  | (none,false) => 0
  | (none,true) => R.height
  | (some e,false) => (R.tile e).top
  | (some e,true) => (R.tile e).bottom

def startX : Option E → ℝ
  | none => 0
  | some e => (R.tile e).left

def endX : Option E → ℝ
  | none => R.width
  | some e => (R.tile e).right

def Meets (p q : Port E) := R.ordinate p = R.ordinate q ∧
  R.startX p.1 ≤ R.endX q.1 ∧ R.startX q.1 ≤ R.endX p.1

def Line := Quotient (Relation.EqvGen.setoid R.Meets)

def lineOf : Port E → R.Line := Quotient.mk _

theorem onto_line : Function.Surjective R.lineOf := Quotient.mk_surjective

instance : Fintype R.Line := Fintype.ofSurjective R.lineOf R.onto_line

theorem ordinate_eq {p q : Port E} (h : Relation.EqvGen R.Meets p q) :
    R.ordinate p = R.ordinate q := by
  induction h with
  | rel _ _ a => exact a.1
  | refl => rfl
  | symm _ _ _ a => exact a.symm
  | trans _ _ _ _ _ a b => exact a.trans b

def lineY : R.Line → ℝ := Quotient.lift R.ordinate fun _ _ h => R.ordinate_eq h

structure Wiring (V : Type*) where
  label : Port E → V
  y : V → ℝ
  ordinate : ∀ p, y (label p) = R.ordinate p
  agree : ∀ p q, R.Meets p q → label p = label q
  onto : Function.Surjective label

def horizontal : R.Wiring R.Line where
  label := R.lineOf
  y := R.lineY
  ordinate _ := rfl
  agree p q h := Quotient.sound (Relation.EqvGen.rel p q h)
  onto := R.onto_line

def levels : R.Wiring (Set.range R.ordinate) where
  label p := ⟨R.ordinate p,p,rfl⟩
  y v := v.val
  ordinate _ := rfl
  agree _ _ h := Subtype.ext h.1
  onto := by rintro ⟨_,p,rfl⟩;exact ⟨p,rfl⟩

def current (e : E) := (R.tile e).side

def bandX (e : Option E) := band (R.startX e) (R.endX e)

theorem x_pos (e : Option E) : R.startX e < R.endX e := by
  cases e with
  | none => exact R.tiling.wide
  | some e => exact lt_add_of_pos_right _ (R.side_pos e)

theorem at_X {e : Option E} {x : ℝ} (h : R.bandX e x ≠ 0) :
    R.startX e ≤ x ∧ x < R.endX e := by
  rw [bandX,band_eq (R.x_pos e).le] at h
  exact of_not_not fun p => h (if_neg p)

theorem all_at_X (x z : ℝ) :
    ∑ i, R.bandX (some i) x * jump (R.ordinate (some i,false)) (R.ordinate (some i,true)) z =
      R.bandX none x * jump (R.ordinate (none,false)) (R.ordinate (none,true)) z :=
  jump_of_bands (S := univ) (l := fun i => (R.tile i).top) (r := fun i => (R.tile i).bottom)
    (w := fun i => (R.tile i).X x) (a := 0) (b := R.height)
    (c := band 0 R.width x) (R.tiling.cover x) z

namespace Wiring
variable {R : Squared E} (L : R.Wiring V)

def source := L.label (none,false)
def sink := L.label (none,true)

def graph : DGraph V E :=
  ⟨⟨L.source⟩,fun e => (L.label (some e,false),L.label (some e,true))⟩

theorem y_source : L.y L.source = 0 := L.ordinate _
theorem y_sink : L.y L.sink = R.height := L.ordinate _
theorem y_tail (e : E) : L.y (L.graph.tail e) = (R.tile e).top := L.ordinate _
theorem y_head (e : E) : L.y (L.graph.head e) = (R.tile e).bottom := L.ordinate _

theorem distinct : L.source ≠ L.sink := by
  intro eq
  exact R.tiling.tall.ne (L.y_source.symm.trans ((congrArg L.y eq).trans L.y_sink))

theorem increasing (e : E) : L.y (L.graph.tail e) < L.y (L.graph.head e) := by
  rw [L.y_tail,L.y_head]
  exact lt_add_of_pos_right _ (R.side_pos e)

def height (v : V) := R.height - L.y v

theorem drop_eq (e : E) : L.height (L.graph.tail e) - L.height (L.graph.head e) =
    R.current e := by
  rw [height,height,L.y_tail,L.y_head,Tile.bottom,current]
  ring

theorem cutVector : L.graph.CutVector R.current := ⟨L.height,funext L.drop_eq⟩

theorem simple (p : R.Perfect) : L.graph.Simple := by
  refine ⟨fun e h => (L.increasing e).ne (congrArg L.y h),?_⟩
  intro a b h
  apply p
  change R.current a = R.current b
  rw [← L.drop_eq,← L.drop_eq,DGraph.tail,DGraph.tail,DGraph.head,DGraph.head,h]

def augmented : UGraph V (Option E) :=
  ⟨L.graph.vertices,fun e => s(L.label (e,false), L.label (e,true))⟩

end Wiring
end Squared
end
end Xu.Tiling
