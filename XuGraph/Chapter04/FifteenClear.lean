import XuGraph.Chapter04.FifteenTable

namespace Xu.Tiling.Fifteen
open LevelSearch LevelSearch.Reduced LevelSearch.AxisIndex

set_option maxHeartbeats 230000000
set_option maxRecDepth 32768
set_option Elab.async false

set_option synthInstance.maxSize 4096

def possible (i : ℕ) :=
  GridBoxes (AxisIndex.row 15 (file.codes i)).piece (AxisIndex.row 15 (file.codes i)).width
    (AxisIndex.row 15 (file.codes i)).height

theorem reject2609 : ∀ i : Fin 6, ¬ possible (2609+i.val) := by
  unfold possible GridBoxes
  decide +kernel

theorem reject2615 : ∀ i : Fin 6, ¬ possible (2615+i.val) := by
  unfold possible GridBoxes
  decide +kernel

theorem reject2621 : ∀ i : Fin 6, ¬ possible (2621+i.val) := by
  unfold possible GridBoxes
  decide +kernel

theorem reject2627 : ∀ i : Fin 6, ¬ possible (2627+i.val) := by
  unfold possible GridBoxes
  decide +kernel

theorem reject2633 : ∀ i : Fin 6, ¬ possible (2633+i.val) := by
  unfold possible GridBoxes
  decide +kernel

theorem reject2639 : ∀ i : Fin 6, ¬ possible (2639+i.val) := by
  unfold possible GridBoxes
  decide +kernel

theorem reject2645 : ∀ i : Fin 6, ¬ possible (2645+i.val) := by
  unfold possible GridBoxes
  decide +kernel

theorem reject2651 : ∀ i : Fin 6, ¬ possible (2651+i.val) := by
  unfold possible GridBoxes
  decide +kernel

theorem reject2657 : ∀ i : Fin 6, ¬ possible (2657+i.val) := by
  unfold possible GridBoxes
  decide +kernel

theorem reject2663 : ∀ i : Fin 6, ¬ possible (2663+i.val) := by
  unfold possible GridBoxes
  decide +kernel

theorem reject2669 : ∀ i : Fin 6, ¬ possible (2669+i.val) := by
  unfold possible GridBoxes
  decide +kernel

theorem reject2675 : ∀ i : Fin 6, ¬ possible (2675+i.val) := by
  unfold possible GridBoxes
  decide +kernel

theorem reject2681 : ∀ i : Fin 6, ¬ possible (2681+i.val) := by
  unfold possible GridBoxes
  decide +kernel

theorem reject2687 : ∀ i : Fin 6, ¬ possible (2687+i.val) := by
  unfold possible GridBoxes
  decide +kernel

theorem reject2693 : ∀ i : Fin 6, ¬ possible (2693+i.val) := by
  unfold possible GridBoxes
  decide +kernel

theorem reject2699 : ∀ i : Fin 6, ¬ possible (2699+i.val) := by
  unfold possible GridBoxes
  decide +kernel

theorem reject2705 : ∀ i : Fin 6, ¬ possible (2705+i.val) := by
  unfold possible GridBoxes
  decide +kernel

theorem reject2711 : ∀ i : Fin 6, ¬ possible (2711+i.val) := by
  unfold possible GridBoxes
  decide +kernel

theorem reject2717 : ∀ i : Fin 6, ¬ possible (2717+i.val) := by
  unfold possible GridBoxes
  decide +kernel

theorem reject2723 : ∀ i : Fin 6, ¬ possible (2723+i.val) := by
  unfold possible GridBoxes
  decide +kernel

theorem reject2729 : ∀ i : Fin 6, ¬ possible (2729+i.val) := by
  unfold possible GridBoxes
  decide +kernel

theorem reject2735 : ∀ i : Fin 6, ¬ possible (2735+i.val) := by
  unfold possible GridBoxes
  decide +kernel

theorem reject2741 : ∀ i : Fin 6, ¬ possible (2741+i.val) := by
  unfold possible GridBoxes
  decide +kernel

theorem reject2747 : ∀ i : Fin 6, ¬ possible (2747+i.val) := by
  unfold possible GridBoxes
  decide +kernel

theorem reject2753 : ∀ i : Fin 6, ¬ possible (2753+i.val) := by
  unfold possible GridBoxes
  decide +kernel

theorem reject2759 : ∀ i : Fin 6, ¬ possible (2759+i.val) := by
  unfold possible GridBoxes
  decide +kernel

theorem reject2765 : ∀ i : Fin 6, ¬ possible (2765+i.val) := by
  unfold possible GridBoxes
  decide +kernel

theorem reject2771 : ∀ i : Fin 6, ¬ possible (2771+i.val) := by
  unfold possible GridBoxes
  decide +kernel

theorem reject2777 : ∀ i : Fin 6, ¬ possible (2777+i.val) := by
  unfold possible GridBoxes
  decide +kernel

theorem reject2783 : ∀ i : Fin 6, ¬ possible (2783+i.val) := by
  unfold possible GridBoxes
  decide +kernel

theorem reject2789 : ∀ i : Fin 6, ¬ possible (2789+i.val) := by
  unfold possible GridBoxes
  decide +kernel

theorem reject2795 : ∀ i : Fin 6, ¬ possible (2795+i.val) := by
  unfold possible GridBoxes
  decide +kernel

theorem reject2801 : ∀ i : Fin 6, ¬ possible (2801+i.val) := by
  unfold possible GridBoxes
  decide +kernel

theorem reject2807 : ∀ i : Fin 6, ¬ possible (2807+i.val) := by
  unfold possible GridBoxes
  decide +kernel

theorem reject2813 : ∀ i : Fin 6, ¬ possible (2813+i.val) := by
  unfold possible GridBoxes
  decide +kernel

theorem reject2819 : ∀ i : Fin 6, ¬ possible (2819+i.val) := by
  unfold possible GridBoxes
  decide +kernel

theorem reject2825 : ∀ i : Fin 6, ¬ possible (2825+i.val) := by
  unfold possible GridBoxes
  decide +kernel

theorem reject2831 : ∀ i : Fin 6, ¬ possible (2831+i.val) := by
  unfold possible GridBoxes
  decide +kernel

theorem reject2837 : ∀ i : Fin 6, ¬ possible (2837+i.val) := by
  unfold possible GridBoxes
  decide +kernel

theorem reject2843 : ∀ i : Fin 6, ¬ possible (2843+i.val) := by
  unfold possible GridBoxes
  decide +kernel

theorem reject2849 : ∀ i : Fin 6, ¬ possible (2849+i.val) := by
  unfold possible GridBoxes
  decide +kernel

theorem reject2855 : ∀ i : Fin 6, ¬ possible (2855+i.val) := by
  unfold possible GridBoxes
  decide +kernel

theorem reject2861 : ∀ i : Fin 6, ¬ possible (2861+i.val) := by
  unfold possible GridBoxes
  decide +kernel

theorem reject2867 : ∀ i : Fin 6, ¬ possible (2867+i.val) := by
  unfold possible GridBoxes
  decide +kernel

theorem cleared : Cleared file 15 2609 2873 := by
  intro i p q
  by_cases x : i < 2615
  · have d := reject2609 ⟨i-2609,by omega⟩
    dsimp only at d
    rw [Nat.add_sub_of_le (by omega)] at d
    exact d
  by_cases x : i < 2621
  · have d := reject2615 ⟨i-2615,by omega⟩
    dsimp only at d
    rw [Nat.add_sub_of_le (by omega)] at d
    exact d
  by_cases x : i < 2627
  · have d := reject2621 ⟨i-2621,by omega⟩
    dsimp only at d
    rw [Nat.add_sub_of_le (by omega)] at d
    exact d
  by_cases x : i < 2633
  · have d := reject2627 ⟨i-2627,by omega⟩
    dsimp only at d
    rw [Nat.add_sub_of_le (by omega)] at d
    exact d
  by_cases x : i < 2639
  · have d := reject2633 ⟨i-2633,by omega⟩
    dsimp only at d
    rw [Nat.add_sub_of_le (by omega)] at d
    exact d
  by_cases x : i < 2645
  · have d := reject2639 ⟨i-2639,by omega⟩
    dsimp only at d
    rw [Nat.add_sub_of_le (by omega)] at d
    exact d
  by_cases x : i < 2651
  · have d := reject2645 ⟨i-2645,by omega⟩
    dsimp only at d
    rw [Nat.add_sub_of_le (by omega)] at d
    exact d
  by_cases x : i < 2657
  · have d := reject2651 ⟨i-2651,by omega⟩
    dsimp only at d
    rw [Nat.add_sub_of_le (by omega)] at d
    exact d
  by_cases x : i < 2663
  · have d := reject2657 ⟨i-2657,by omega⟩
    dsimp only at d
    rw [Nat.add_sub_of_le (by omega)] at d
    exact d
  by_cases x : i < 2669
  · have d := reject2663 ⟨i-2663,by omega⟩
    dsimp only at d
    rw [Nat.add_sub_of_le (by omega)] at d
    exact d
  by_cases x : i < 2675
  · have d := reject2669 ⟨i-2669,by omega⟩
    dsimp only at d
    rw [Nat.add_sub_of_le (by omega)] at d
    exact d
  by_cases x : i < 2681
  · have d := reject2675 ⟨i-2675,by omega⟩
    dsimp only at d
    rw [Nat.add_sub_of_le (by omega)] at d
    exact d
  by_cases x : i < 2687
  · have d := reject2681 ⟨i-2681,by omega⟩
    dsimp only at d
    rw [Nat.add_sub_of_le (by omega)] at d
    exact d
  by_cases x : i < 2693
  · have d := reject2687 ⟨i-2687,by omega⟩
    dsimp only at d
    rw [Nat.add_sub_of_le (by omega)] at d
    exact d
  by_cases x : i < 2699
  · have d := reject2693 ⟨i-2693,by omega⟩
    dsimp only at d
    rw [Nat.add_sub_of_le (by omega)] at d
    exact d
  by_cases x : i < 2705
  · have d := reject2699 ⟨i-2699,by omega⟩
    dsimp only at d
    rw [Nat.add_sub_of_le (by omega)] at d
    exact d
  by_cases x : i < 2711
  · have d := reject2705 ⟨i-2705,by omega⟩
    dsimp only at d
    rw [Nat.add_sub_of_le (by omega)] at d
    exact d
  by_cases x : i < 2717
  · have d := reject2711 ⟨i-2711,by omega⟩
    dsimp only at d
    rw [Nat.add_sub_of_le (by omega)] at d
    exact d
  by_cases x : i < 2723
  · have d := reject2717 ⟨i-2717,by omega⟩
    dsimp only at d
    rw [Nat.add_sub_of_le (by omega)] at d
    exact d
  by_cases x : i < 2729
  · have d := reject2723 ⟨i-2723,by omega⟩
    dsimp only at d
    rw [Nat.add_sub_of_le (by omega)] at d
    exact d
  by_cases x : i < 2735
  · have d := reject2729 ⟨i-2729,by omega⟩
    dsimp only at d
    rw [Nat.add_sub_of_le (by omega)] at d
    exact d
  by_cases x : i < 2741
  · have d := reject2735 ⟨i-2735,by omega⟩
    dsimp only at d
    rw [Nat.add_sub_of_le (by omega)] at d
    exact d
  by_cases x : i < 2747
  · have d := reject2741 ⟨i-2741,by omega⟩
    dsimp only at d
    rw [Nat.add_sub_of_le (by omega)] at d
    exact d
  by_cases x : i < 2753
  · have d := reject2747 ⟨i-2747,by omega⟩
    dsimp only at d
    rw [Nat.add_sub_of_le (by omega)] at d
    exact d
  by_cases x : i < 2759
  · have d := reject2753 ⟨i-2753,by omega⟩
    dsimp only at d
    rw [Nat.add_sub_of_le (by omega)] at d
    exact d
  by_cases x : i < 2765
  · have d := reject2759 ⟨i-2759,by omega⟩
    dsimp only at d
    rw [Nat.add_sub_of_le (by omega)] at d
    exact d
  by_cases x : i < 2771
  · have d := reject2765 ⟨i-2765,by omega⟩
    dsimp only at d
    rw [Nat.add_sub_of_le (by omega)] at d
    exact d
  by_cases x : i < 2777
  · have d := reject2771 ⟨i-2771,by omega⟩
    dsimp only at d
    rw [Nat.add_sub_of_le (by omega)] at d
    exact d
  by_cases x : i < 2783
  · have d := reject2777 ⟨i-2777,by omega⟩
    dsimp only at d
    rw [Nat.add_sub_of_le (by omega)] at d
    exact d
  by_cases x : i < 2789
  · have d := reject2783 ⟨i-2783,by omega⟩
    dsimp only at d
    rw [Nat.add_sub_of_le (by omega)] at d
    exact d
  by_cases x : i < 2795
  · have d := reject2789 ⟨i-2789,by omega⟩
    dsimp only at d
    rw [Nat.add_sub_of_le (by omega)] at d
    exact d
  by_cases x : i < 2801
  · have d := reject2795 ⟨i-2795,by omega⟩
    dsimp only at d
    rw [Nat.add_sub_of_le (by omega)] at d
    exact d
  by_cases x : i < 2807
  · have d := reject2801 ⟨i-2801,by omega⟩
    dsimp only at d
    rw [Nat.add_sub_of_le (by omega)] at d
    exact d
  by_cases x : i < 2813
  · have d := reject2807 ⟨i-2807,by omega⟩
    dsimp only at d
    rw [Nat.add_sub_of_le (by omega)] at d
    exact d
  by_cases x : i < 2819
  · have d := reject2813 ⟨i-2813,by omega⟩
    dsimp only at d
    rw [Nat.add_sub_of_le (by omega)] at d
    exact d
  by_cases x : i < 2825
  · have d := reject2819 ⟨i-2819,by omega⟩
    dsimp only at d
    rw [Nat.add_sub_of_le (by omega)] at d
    exact d
  by_cases x : i < 2831
  · have d := reject2825 ⟨i-2825,by omega⟩
    dsimp only at d
    rw [Nat.add_sub_of_le (by omega)] at d
    exact d
  by_cases x : i < 2837
  · have d := reject2831 ⟨i-2831,by omega⟩
    dsimp only at d
    rw [Nat.add_sub_of_le (by omega)] at d
    exact d
  by_cases x : i < 2843
  · have d := reject2837 ⟨i-2837,by omega⟩
    dsimp only at d
    rw [Nat.add_sub_of_le (by omega)] at d
    exact d
  by_cases x : i < 2849
  · have d := reject2843 ⟨i-2843,by omega⟩
    dsimp only at d
    rw [Nat.add_sub_of_le (by omega)] at d
    exact d
  by_cases x : i < 2855
  · have d := reject2849 ⟨i-2849,by omega⟩
    dsimp only at d
    rw [Nat.add_sub_of_le (by omega)] at d
    exact d
  by_cases x : i < 2861
  · have d := reject2855 ⟨i-2855,by omega⟩
    dsimp only at d
    rw [Nat.add_sub_of_le (by omega)] at d
    exact d
  by_cases x : i < 2867
  · have d := reject2861 ⟨i-2861,by omega⟩
    dsimp only at d
    rw [Nat.add_sub_of_le (by omega)] at d
    exact d
  by_cases x : i < 2873
  · have d := reject2867 ⟨i-2867,by omega⟩
    dsimp only at d
    rw [Nat.add_sub_of_le (by omega)] at d
    exact d
  omega

end Xu.Tiling.Fifteen
