import XuGraph.Chapter04.TileCertificate

namespace Xu
open Tiling
set_option maxRecDepth 8000
set_option maxHeartbeats 2600000

namespace Sprague.SeedA

def pieces : Fin 14 → Piece := fun i =>
  #v[⟨0,0,300⟩,⟨300,0,264⟩,⟨564,0,256⟩,⟨564,256,8⟩,⟨572,256,248⟩,
    ⟨300,264,32⟩,⟨332,264,240⟩,⟨300,296,4⟩,⟨304,296,28⟩,⟨0,300,204⟩,
    ⟨204,300,76⟩,⟨280,300,24⟩,⟨280,324,52⟩,⟨204,376,128⟩][i]

theorem certificate : Certificate pieces 820 504 := by
  unfold Certificate CheckAt
  decide +kernel

def rectangle := fromGrid pieces 820 504 (by decide) certificate

theorem perfect : rectangle.Perfect := by
  apply grid_perfect
  unfold DistinctSizes
  decide +kernel

theorem dimensions : rectangle.order = 14 ∧ rectangle.width = 820 ∧ rectangle.height = 504 := by
  norm_num [rectangle,fromGrid,Squared.order]

end Sprague.SeedA

namespace Sprague.SeedB

def pieces : Fin 16 → Piece := fun i =>
  #v[⟨0,0,293⟩,⟨293,0,244⟩,⟨537,0,283⟩,⟨293,244,84⟩,⟨377,244,121⟩,
    ⟨498,244,39⟩,⟨498,283,101⟩,⟨599,283,221⟩,⟨0,293,211⟩,⟨211,293,82⟩,
    ⟨293,328,47⟩,⟨340,328,37⟩,⟨340,365,139⟩,⟨479,365,19⟩,⟨211,375,129⟩,
    ⟨479,384,120⟩][i]

theorem certificate : Certificate pieces 820 504 := by
  unfold Certificate CheckAt
  decide +kernel

def rectangle := fromGrid pieces 820 504 (by decide) certificate

theorem perfect : rectangle.Perfect := by
  apply grid_perfect
  unfold DistinctSizes
  decide +kernel

theorem dimensions : rectangle.order = 16 ∧ rectangle.width = 820 ∧ rectangle.height = 504 := by
  norm_num [rectangle,fromGrid,Squared.order]

end Sprague.SeedB

namespace Sprague.SeedC

def pieces : Fin 22 → Piece := fun i =>
  #v[⟨0,0,61⟩,⟨61,0,52⟩,⟨113,0,41⟩,⟨113,41,11⟩,⟨124,41,30⟩,
    ⟨61,52,9⟩,⟨70,52,35⟩,⟨105,52,19⟩,⟨0,61,46⟩,⟨46,61,24⟩,
    ⟨105,71,16⟩,⟨121,71,33⟩,⟨46,85,22⟩,⟨68,85,2⟩,⟨68,87,36⟩,
    ⟨104,87,17⟩,⟨104,104,50⟩,⟨0,107,47⟩,⟨47,107,21⟩,⟨68,123,5⟩,
    ⟨73,123,31⟩,⟨47,128,26⟩][i]

theorem certificate : Certificate pieces 154 154 := by
  unfold Certificate CheckAt
  decide +kernel

def rectangle := fromGrid pieces 154 154 (by decide) certificate

theorem perfect : rectangle.Perfect := by
  apply grid_perfect
  unfold DistinctSizes
  decide +kernel

theorem dimensions : rectangle.order = 22 ∧ rectangle.width = 154 ∧ rectangle.height = 154 ∧ rectangle.IsSquare := by
  norm_num [rectangle,fromGrid,Squared.order,Squared.IsSquare]

end Sprague.SeedC

namespace Sprague.SeedD

def pieces : Fin 24 → Piece := fun i =>
  #v[⟨0,0,104⟩,⟨104,0,77⟩,⟨181,0,72⟩,⟨181,72,31⟩,⟨212,72,18⟩,
    ⟨230,72,23⟩,⟨104,77,27⟩,⟨131,77,50⟩,⟨212,90,13⟩,⟨225,90,5⟩,
    ⟨225,95,28⟩,⟨181,103,24⟩,⟨205,103,20⟩,⟨0,104,70⟩,⟨70,104,61⟩,
    ⟨205,123,4⟩,⟨209,123,44⟩,⟨131,127,38⟩,⟨169,127,40⟩,⟨70,165,9⟩,
    ⟨79,165,88⟩,⟨167,165,2⟩,⟨167,167,86⟩,⟨0,174,79⟩][i]

theorem certificate : Certificate pieces 253 253 := by
  unfold Certificate CheckAt
  decide +kernel

def rectangle := fromGrid pieces 253 253 (by decide) certificate

theorem perfect : rectangle.Perfect := by
  apply grid_perfect
  unfold DistinctSizes
  decide +kernel

theorem dimensions : rectangle.order = 24 ∧ rectangle.width = 253 ∧ rectangle.height = 253 ∧ rectangle.IsSquare := by
  norm_num [rectangle,fromGrid,Squared.order,Squared.IsSquare]

end Sprague.SeedD

end Xu
