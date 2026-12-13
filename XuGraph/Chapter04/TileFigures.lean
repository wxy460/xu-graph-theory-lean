import XuGraph.Chapter04.TileCertificate

namespace Xu
open Tiling
set_option maxRecDepth 8000
set_option maxHeartbeats 2600000

namespace Figure429

def pieces : Fin 9 → Piece := fun i =>
  #v[⟨0,0,18⟩,⟨18,0,15⟩,⟨18,15,7⟩,⟨25,15,8⟩,⟨14,18,4⟩,
    ⟨0,18,14⟩,⟨24,22,1⟩,⟨14,22,10⟩,⟨24,23,9⟩][i]

theorem certificate : Certificate pieces 33 32 := by
  unfold Certificate CheckAt
  decide +kernel

def rectangle := fromGrid pieces 33 32 (by decide) certificate

theorem perfect : rectangle.Perfect := by
  apply grid_perfect
  unfold DistinctSizes
  decide +kernel

theorem simple : rectangle.Simple := by
  apply grid_simple
  unfold CornerTest
  decide +kernel

theorem dimensions : rectangle.order = 9 ∧ rectangle.width = 33 ∧ rectangle.height = 32 := by
  norm_num [rectangle,fromGrid,Squared.order]

end Figure429

namespace Figure430

def pieces : Fin 21 → Piece := fun i =>
  #v[⟨0,0,50⟩,⟨50,0,35⟩,⟨85,0,27⟩,⟨85,27,8⟩,⟨93,27,19⟩,
    ⟨50,35,15⟩,⟨65,35,17⟩,⟨82,35,11⟩,⟨82,46,6⟩,⟨88,46,24⟩,
    ⟨63,50,2⟩,⟨54,50,9⟩,⟨29,50,25⟩,⟨0,50,29⟩,⟨63,52,7⟩,
    ⟨70,52,18⟩,⟨54,59,16⟩,⟨29,75,4⟩,⟨33,75,37⟩,⟨0,79,33⟩,
    ⟨70,70,42⟩][i]

theorem certificate : Certificate pieces 112 112 := by
  unfold Certificate CheckAt
  decide +kernel

def rectangle := fromGrid pieces 112 112 (by decide) certificate

theorem perfect : rectangle.Perfect := by
  apply grid_perfect
  unfold DistinctSizes
  decide +kernel

theorem simple : rectangle.Simple := by
  apply grid_simple
  unfold CornerTest
  decide +kernel

theorem dimensions : rectangle.order = 21 ∧ rectangle.width = 112 ∧ rectangle.height = 112 ∧ rectangle.IsSquare := by
  norm_num [rectangle,fromGrid,Squared.order,Squared.IsSquare]

end Figure430

namespace Figure431

def pieces : Fin 9 → Piece := fun i =>
  #v[⟨0,0,25⟩,⟨25,0,16⟩,⟨41,0,28⟩,⟨25,16,9⟩,⟨34,16,7⟩,
    ⟨34,23,2⟩,⟨36,23,5⟩,⟨0,25,36⟩,⟨36,28,33⟩][i]

theorem certificate : Certificate pieces 69 61 := by
  unfold Certificate CheckAt
  decide +kernel

def rectangle := fromGrid pieces 69 61 (by decide) certificate

theorem perfect : rectangle.Perfect := by
  apply grid_perfect
  unfold DistinctSizes
  decide +kernel

theorem simple : rectangle.Simple := by
  apply grid_simple
  unfold CornerTest
  decide +kernel

theorem dimensions : rectangle.order = 9 ∧ rectangle.width = 69 ∧ rectangle.height = 61 := by
  norm_num [rectangle,fromGrid,Squared.order]

end Figure431

end Xu
