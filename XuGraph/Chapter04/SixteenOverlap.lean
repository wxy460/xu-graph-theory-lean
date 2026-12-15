import XuGraph.Chapter04.SixteenTable
import XuGraph.Chapter04.AxisOverlap

namespace Xu.Tiling.Sixteen
open LevelSearch.AxisIndex

def invalid : Finset (Fin 9019) := {3607,5293,7955}

theorem crossings :
    overlap (row 16 (file.codes 3607)) 6 0 121 53 ∧
    overlap (row 16 (file.codes 5293)) 12 6 35 37 ∧
    overlap (row 16 (file.codes 7955)) 6 0 83 41 := by
  decide +kernel

theorem skipped : Skipped file 16 invalid := by
  intro j p R h
  simp only [invalid,Finset.mem_insert,Finset.mem_singleton] at p
  rcases p with rfl | rfl | rfl
  · exact no_overlap crossings.1 h
  · exact no_overlap crossings.2.1 h
  · exact no_overlap crossings.2.2 h

end Xu.Tiling.Sixteen
