import XuGraph.Chapter04.FourteenTable

namespace Xu.Tiling.Fourteen
open LevelSearch LevelSearch.Reduced LevelSearch.AxisIndex

set_option maxHeartbeats 230000000
set_option maxRecDepth 32768
set_option Elab.async false

set_option synthInstance.maxSize 4096

def possible (i : ℕ) :=
  GridBoxes (AxisIndex.row 14 (file.codes i)).piece (AxisIndex.row 14 (file.codes i)).width
    (AxisIndex.row 14 (file.codes i)).height

theorem reject744 : ∀ i : Fin 6, ¬ possible (744+i.val) := by
  unfold possible GridBoxes
  decide +kernel

theorem reject750 : ∀ i : Fin 6, ¬ possible (750+i.val) := by
  unfold possible GridBoxes
  decide +kernel

theorem reject756 : ∀ i : Fin 6, ¬ possible (756+i.val) := by
  unfold possible GridBoxes
  decide +kernel

theorem reject762 : ∀ i : Fin 6, ¬ possible (762+i.val) := by
  unfold possible GridBoxes
  decide +kernel

theorem reject768 : ∀ i : Fin 6, ¬ possible (768+i.val) := by
  unfold possible GridBoxes
  decide +kernel

theorem reject774 : ∀ i : Fin 6, ¬ possible (774+i.val) := by
  unfold possible GridBoxes
  decide +kernel

theorem reject780 : ∀ i : Fin 6, ¬ possible (780+i.val) := by
  unfold possible GridBoxes
  decide +kernel

theorem reject786 : ∀ i : Fin 6, ¬ possible (786+i.val) := by
  unfold possible GridBoxes
  decide +kernel

theorem cleared : Cleared file 14 744 792 := by
  intro i p q
  by_cases x : i < 750
  · have d := reject744 ⟨i-744,by omega⟩
    dsimp only at d
    rw [Nat.add_sub_of_le (by omega)] at d
    exact d
  by_cases x : i < 756
  · have d := reject750 ⟨i-750,by omega⟩
    dsimp only at d
    rw [Nat.add_sub_of_le (by omega)] at d
    exact d
  by_cases x : i < 762
  · have d := reject756 ⟨i-756,by omega⟩
    dsimp only at d
    rw [Nat.add_sub_of_le (by omega)] at d
    exact d
  by_cases x : i < 768
  · have d := reject762 ⟨i-762,by omega⟩
    dsimp only at d
    rw [Nat.add_sub_of_le (by omega)] at d
    exact d
  by_cases x : i < 774
  · have d := reject768 ⟨i-768,by omega⟩
    dsimp only at d
    rw [Nat.add_sub_of_le (by omega)] at d
    exact d
  by_cases x : i < 780
  · have d := reject774 ⟨i-774,by omega⟩
    dsimp only at d
    rw [Nat.add_sub_of_le (by omega)] at d
    exact d
  by_cases x : i < 786
  · have d := reject780 ⟨i-780,by omega⟩
    dsimp only at d
    rw [Nat.add_sub_of_le (by omega)] at d
    exact d
  by_cases x : i < 792
  · have d := reject786 ⟨i-786,by omega⟩
    dsimp only at d
    rw [Nat.add_sub_of_le (by omega)] at d
    exact d
  omega

end Xu.Tiling.Fourteen
