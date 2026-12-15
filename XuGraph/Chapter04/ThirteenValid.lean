import XuGraph.Chapter04.ThirteenModels

namespace Xu.Tiling.Thirteen
open LevelSearch Template Frame

set_option Elab.async false
set_option maxHeartbeats 90000000
set_option maxRecDepth 16000

def memberAt (k : ℕ) (j : Fin 7) : Fin 217 := ⟨(7*k+j.val)%217,by omega⟩

def Accepted (k : ℕ) :=
  ∀ j, Valid (examples (memberAt k j)) ∧
    (GridBoxes (examples (memberAt k j)).piece (examples (memberAt k j)).width
      (examples (memberAt k j)).height ↔ (memberAt k j).val < 213)

set_option synthInstance.maxSize 2048

theorem check0 : Accepted 0 := by
  unfold Accepted Valid Certificate DistinctSizes CheckAt GridBoxes
  decide +kernel

theorem check1 : Accepted 1 := by
  unfold Accepted Valid Certificate DistinctSizes CheckAt GridBoxes
  decide +kernel

theorem check2 : Accepted 2 := by
  unfold Accepted Valid Certificate DistinctSizes CheckAt GridBoxes
  decide +kernel

theorem check3 : Accepted 3 := by
  unfold Accepted Valid Certificate DistinctSizes CheckAt GridBoxes
  decide +kernel

theorem check4 : Accepted 4 := by
  unfold Accepted Valid Certificate DistinctSizes CheckAt GridBoxes
  decide +kernel

theorem check5 : Accepted 5 := by
  unfold Accepted Valid Certificate DistinctSizes CheckAt GridBoxes
  decide +kernel

theorem check6 : Accepted 6 := by
  unfold Accepted Valid Certificate DistinctSizes CheckAt GridBoxes
  decide +kernel

theorem check7 : Accepted 7 := by
  unfold Accepted Valid Certificate DistinctSizes CheckAt GridBoxes
  decide +kernel

theorem check8 : Accepted 8 := by
  unfold Accepted Valid Certificate DistinctSizes CheckAt GridBoxes
  decide +kernel

theorem check9 : Accepted 9 := by
  unfold Accepted Valid Certificate DistinctSizes CheckAt GridBoxes
  decide +kernel

theorem check10 : Accepted 10 := by
  unfold Accepted Valid Certificate DistinctSizes CheckAt GridBoxes
  decide +kernel

theorem check11 : Accepted 11 := by
  unfold Accepted Valid Certificate DistinctSizes CheckAt GridBoxes
  decide +kernel

theorem check12 : Accepted 12 := by
  unfold Accepted Valid Certificate DistinctSizes CheckAt GridBoxes
  decide +kernel

theorem check13 : Accepted 13 := by
  unfold Accepted Valid Certificate DistinctSizes CheckAt GridBoxes
  decide +kernel

theorem check14 : Accepted 14 := by
  unfold Accepted Valid Certificate DistinctSizes CheckAt GridBoxes
  decide +kernel

theorem check15 : Accepted 15 := by
  unfold Accepted Valid Certificate DistinctSizes CheckAt GridBoxes
  decide +kernel

theorem check16 : Accepted 16 := by
  unfold Accepted Valid Certificate DistinctSizes CheckAt GridBoxes
  decide +kernel

theorem check17 : Accepted 17 := by
  unfold Accepted Valid Certificate DistinctSizes CheckAt GridBoxes
  decide +kernel

theorem check18 : Accepted 18 := by
  unfold Accepted Valid Certificate DistinctSizes CheckAt GridBoxes
  decide +kernel

theorem check19 : Accepted 19 := by
  unfold Accepted Valid Certificate DistinctSizes CheckAt GridBoxes
  decide +kernel

theorem check20 : Accepted 20 := by
  unfold Accepted Valid Certificate DistinctSizes CheckAt GridBoxes
  decide +kernel

theorem check21 : Accepted 21 := by
  unfold Accepted Valid Certificate DistinctSizes CheckAt GridBoxes
  decide +kernel

theorem check22 : Accepted 22 := by
  unfold Accepted Valid Certificate DistinctSizes CheckAt GridBoxes
  decide +kernel

theorem check23 : Accepted 23 := by
  unfold Accepted Valid Certificate DistinctSizes CheckAt GridBoxes
  decide +kernel

theorem check24 : Accepted 24 := by
  unfold Accepted Valid Certificate DistinctSizes CheckAt GridBoxes
  decide +kernel

theorem check25 : Accepted 25 := by
  unfold Accepted Valid Certificate DistinctSizes CheckAt GridBoxes
  decide +kernel

theorem check26 : Accepted 26 := by
  unfold Accepted Valid Certificate DistinctSizes CheckAt GridBoxes
  decide +kernel

theorem check27 : Accepted 27 := by
  unfold Accepted Valid Certificate DistinctSizes CheckAt GridBoxes
  decide +kernel

theorem check28 : Accepted 28 := by
  unfold Accepted Valid Certificate DistinctSizes CheckAt GridBoxes
  decide +kernel

theorem check29 : Accepted 29 := by
  unfold Accepted Valid Certificate DistinctSizes CheckAt GridBoxes
  decide +kernel

theorem check30 : Accepted 30 := by
  unfold Accepted Valid Certificate DistinctSizes CheckAt GridBoxes
  decide +kernel

theorem accepted (k : ℕ) (hk : k < 31) : Accepted k := by
  have l : k ∈ List.range 31 := List.mem_range.mpr hk
  have r : List.range 31 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] := by decide
  rw [r] at l
  simp only [List.mem_cons,List.not_mem_nil,or_false] at l
  rcases l with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8
  · exact check9
  · exact check10
  · exact check11
  · exact check12
  · exact check13
  · exact check14
  · exact check15
  · exact check16
  · exact check17
  · exact check18
  · exact check19
  · exact check20
  · exact check21
  · exact check22
  · exact check23
  · exact check24
  · exact check25
  · exact check26
  · exact check27
  · exact check28
  · exact check29
  · exact check30

theorem certified_at (i : Fin 217) : Valid (examples i) ∧
    (GridBoxes (examples i).piece (examples i).width (examples i).height ↔ i.val < 213) := by
  let j : Fin 7 := ⟨i.val % 7,by omega⟩
  have e : memberAt (i.val/7) j = i := by
    ext
    simp only [memberAt,j]
    omega
  simpa only [e] using accepted (i.val/7) (by omega) j

theorem correct (i : Fin 217) : Valid (examples i) := (certified_at i).1

end Xu.Tiling.Thirteen
