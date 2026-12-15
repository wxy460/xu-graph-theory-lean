import XuGraph.Chapter04.ThirteenModels
import XuGraph.Chapter04.TileFigures

namespace Xu.Tiling.Thirteen

def equalSizes (i j : Fin 217) :=
  (examples i).width = (examples j).width ∧ (examples i).height = (examples j).height ∧
    ∀ t, ∃ u, ((examples i).piece t).s = ((examples j).piece u).s

theorem twins : equalSizes 4 5 ∧ equalSizes 5 4 ∧
    (examples 4).width = 112 ∧ (examples 4).height = 75 ∧
    (examples 4).piece 0 = ⟨0,0,24⟩ ∧ (examples 5).piece 0 = ⟨0,0,33⟩ := by
  unfold equalSizes
  decide +kernel

def inside (p : Piece) := p.r ≤ 132 ∧ p.b ≤ 128

def fourfold (lr ud : Bool) (p : Piece) : Piece :=
  ⟨4 * (if lr then 33-p.r else p.x),4 * (if ud then 32-p.b else p.y),4*p.s⟩

def containsNine (i : Fin 217) (lr ud : Bool) :=
  (examples i).width = 261 ∧ (examples i).height = 259 ∧
    (∀ j, ∃ k, (examples i).piece k = fourfold lr ud (Figure429.pieces j)) ∧
    ∀ k, inside ((examples i).piece k) ↔
      ∃ j, (examples i).piece k = fourfold lr ud (Figure429.pieces j)

theorem embedded :
    containsNine 213 true true ∧ containsNine 214 false true ∧
    containsNine 215 true false ∧ containsNine 216 false false := by
  unfold containsNine inside
  decide +kernel

theorem remaining_four :
    ∀ i ∈ ([213,214,215,216] : List (Fin 217)), ∀ j, ¬ inside ((examples i).piece j) →
      (examples i).piece j = (examples 213).piece 3 ∨
      (examples i).piece j = (examples 213).piece 10 ∨
      (examples i).piece j = (examples 213).piece 11 ∨
      (examples i).piece j = (examples 213).piece 12 := by
  unfold inside
  decide +kernel

end Xu.Tiling.Thirteen
