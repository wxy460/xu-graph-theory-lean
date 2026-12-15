import XuGraph.Chapter04.SixteenTable
import XuGraph.Chapter04.LevelDistinct

namespace Xu.Tiling.Sixteen
open Finset Frame LevelSearch.AxisIndex

set_option Elab.async false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 24000000
set_option maxRecDepth 16000

def twins (i : Fin 2) := row 16 (file.codes (5300+i.val))

theorem checked : ∀ i, (twins i).Good := by
  unfold Template.Good Certificate DistinctSizes CheckAt GridBoxes
  decide +kernel

noncomputable def exampleAt (i : Fin 2) :=
  (twins i).rectangle (checked i) (by decide)

theorem simple_perfect (i : Fin 2) :
    (exampleAt i).Perfect ∧ (exampleAt i).Simple :=
  Template.certified (checked i) (by decide)

theorem positions :
    (∀ i, (twins i).width = 694 ∧ (twins i).height = 657) ∧
    (∀ j, ((twins 0).piece j).x = ((twins 1).piece j).x ∧
          ((twins 0).piece j).s = ((twins 1).piece j).s) ∧
    (univ.filter (fun j => ((twins 0).piece j).y ≠ ((twins 1).piece j).y)).card = 13 := by
  decide +kernel

theorem counts :
    #(exampleAt 0).heights = 10 ∧ #(exampleAt 0).swap.heights = 9 ∧
    #(exampleAt 1).heights = 9 ∧ #(exampleAt 1).swap.heights = 9 := by
  have a : distinctCoords (twins 0) false = 10 ∧ distinctCoords (twins 0) true = 9 ∧
      distinctCoords (twins 1) false = 9 ∧ distinctCoords (twins 1) true = 9 := by
    decide +kernel
  have g (i : Fin 2) : Valid (twins i) := ⟨(checked i).1,(checked i).2.1⟩
  exact ⟨(figure_heights (twins 0) (g 0) (by decide) false).trans a.1,
    (figure_heights (twins 0) (g 0) (by decide) true).trans a.2.1,
    (figure_heights (twins 1) (g 1) (by decide) false).trans a.2.2.1,
    (figure_heights (twins 1) (g 1) (by decide) true).trans a.2.2.2⟩

theorem different : ¬ (exampleAt 0).Similar (exampleAt 1) := by
  intro e
  have h := e.grid_eq
  rw [Squared.gridCount,Squared.gridCount,counts.1,counts.2.1,counts.2.2.1,counts.2.2.2] at h
  contradiction

end Xu.Tiling.Sixteen
