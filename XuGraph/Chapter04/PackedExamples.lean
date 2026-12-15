import XuGraph.Chapter04.PackedGallery
import XuGraph.Chapter04.SquaredTables.SquareChecks02

namespace Xu.Tiling.Packed

namespace EqualSides

set_option maxRecDepth 12000
set_option maxHeartbeats 30000000

def square (j : Fin 160) : Template 25 := decoded width25_0 j tiles25_0.get

theorem good (j : Fin 160) : (square j).Good := by
  have s := block25_0
  simp only [check,Bool.and_eq_true] at s
  have v := s.1.2
  have e : List.ofFn (fun i : Fin 25 => tiles25_0.get i) = tiles25_0 := List.ofFn_get tiles25_0
  exact screened_good (by decide : 25 ≤ 100)
    (F := fun i : Fin 25 => tiles25_0.get i) (by rw [e]; exact v) j.isLt

def first := square 114
def second := square 124

theorem measurements :
    first.width = 540 ∧ first.height = 540 ∧ second.width = 540 ∧ second.height = 540 ∧
    (∀ i, ∃ j, (first.piece i).s = (second.piece j).s) ∧
    (∀ j, ∃ i, (second.piece j).s = (first.piece i).s) := by decide +kernel

def moved (P Q : Template 25) :=
  ((List.ofFn P.piece).filter fun t => !(List.ofFn Q.piece).contains t).map Piece.s

theorem eight :
    moved first second = [135, 144, 126, 9, 45, 117, 36, 81] ∧
    moved second first = [144, 135, 9, 45, 126, 117, 36, 81] := by decide +kernel

theorem centers : norm first = 354067620 ∧ norm second = 357940068 := by
  decide +kernel

theorem different :
    ¬ (first.rectangle (good 114) (by decide)).Similar (second.rectangle (good 124) (by decide)) := by
  intro h
  have ne := stamp_similar (P := first) (Q := second)
    (measurements.1.trans measurements.2.1.symm) h
  rw [stamp,stamp,centers.1,centers.2,measurements.1,measurements.2.2.1] at ne
  revert ne
  decide

end EqualSides
end Xu.Tiling.Packed
