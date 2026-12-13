import XuGraph.Chapter04.TileAssembly
import XuGraph.Chapter04.TileCertificate

namespace Xu
open Tiling
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

namespace Sprague55

def pieces : Fin 55 → Piece := fun i =>
  #v[⟨0,0,2320⟩,⟨2320,0,1885⟩,⟨2320,1885,1040⟩,⟨3360,1885,429⟩,
    ⟨3789,1885,234⟩,⟨4023,1885,182⟩,⟨4023,2067,52⟩,⟨4075,2067,130⟩,
    ⟨3789,2119,195⟩,⟨3984,2119,91⟩,⟨4075,2197,13⟩,⟨4088,2197,117⟩,
    ⟨3984,2210,104⟩,⟨3360,2314,325⟩,⟨3685,2314,221⟩,⟨3906,2314,299⟩,
    ⟨0,2320,957⟩,⟨957,2320,725⟩,⟨1682,2320,638⟩,⟨3685,2535,143⟩,
    ⟨3828,2535,78⟩,⟨3828,2613,65⟩,⟨3893,2613,312⟩,⟨3360,2639,286⟩,
    ⟨3646,2639,39⟩,⟨3646,2678,247⟩,⟨2320,2925,705⟩,⟨3025,2925,565⟩,
    ⟨3590,2925,615⟩,⟨1682,2958,87⟩,⟨1769,2958,551⟩,⟨957,3045,493⟩,
    ⟨1450,3045,319⟩,⟨0,3277,522⟩,⟨522,3277,435⟩,⟨1450,3364,174⟩,
    ⟨1624,3364,145⟩,⟨3025,3490,140⟩,⟨3165,3490,375⟩,⟨3540,3490,50⟩,
    ⟨1624,3509,696⟩,⟨957,3538,667⟩,⟨3540,3540,665⟩,⟨2320,3630,575⟩,
    ⟨2895,3630,270⟩,⟨522,3712,203⟩,⟨725,3712,232⟩,⟨0,3799,406⟩,
    ⟨406,3799,116⟩,⟨3165,3865,35⟩,⟨3200,3865,340⟩,⟨2895,3900,305⟩,
    ⟨406,3915,290⟩,⟨696,3915,29⟩,⟨696,3944,261⟩][i]

theorem certificate : Certificate pieces 4205 4205 := by
  unfold Certificate CheckAt
  decide +kernel

def rectangle := fromGrid pieces 4205 4205 (by decide) certificate

theorem perfect : rectangle.Perfect := by
  apply grid_perfect
  unfold DistinctSizes
  decide +kernel

theorem dimensions : rectangle.order = 55 ∧ rectangle.width = 4205 ∧ rectangle.height = 4205 ∧
    rectangle.IsSquare := by
  norm_num [rectangle,fromGrid,Squared.order,Squared.IsSquare]

end Sprague55

namespace Tutte26

def pieces : Fin 26 → Piece := fun i =>
  #v[⟨0,0,231⟩,⟨231,0,209⟩,⟨440,0,168⟩,⟨440,168,41⟩,
    ⟨481,168,42⟩,⟨523,168,85⟩,⟨231,209,205⟩,⟨436,209,44⟩,
    ⟨480,209,1⟩,⟨480,210,43⟩,⟨0,231,136⟩,⟨136,231,95⟩,
    ⟨436,253,172⟩,⟨136,326,34⟩,⟨170,326,61⟩,⟨136,360,7⟩,
    ⟨143,360,27⟩,⟨0,367,123⟩,⟨123,367,20⟩,⟨123,387,108⟩,
    ⟨231,414,194⟩,⟨425,414,11⟩,⟨425,425,183⟩,⟨0,490,118⟩,
    ⟨118,490,5⟩,⟨118,495,113⟩][i]

theorem certificate : Certificate pieces 608 608 := by
  unfold Certificate CheckAt
  decide +kernel

def rectangle := fromGrid pieces 608 608 (by decide) certificate

theorem perfect : rectangle.Perfect := by
  apply grid_perfect
  unfold DistinctSizes
  decide +kernel

theorem dimensions : rectangle.order = 26 ∧ rectangle.width = 608 ∧ rectangle.height = 608 ∧
    rectangle.IsSquare := by
  norm_num [rectangle,fromGrid,Squared.order,Squared.IsSquare]

end Tutte26

namespace Wilson25

def pieces : Fin 25 → Piece := fun i =>
  #v[⟨0,0,211⟩,⟨211,0,149⟩,⟨360,0,143⟩,⟨360,143,93⟩,
    ⟨453,143,50⟩,⟨211,149,62⟩,⟨273,149,87⟩,⟨453,193,27⟩,
    ⟨480,193,23⟩,⟨0,211,135⟩,⟨135,211,113⟩,⟨248,211,25⟩,
    ⟨480,216,4⟩,⟨484,216,19⟩,⟨453,220,16⟩,⟨469,220,15⟩,
    ⟨469,235,34⟩,⟨248,236,88⟩,⟨336,236,100⟩,⟨436,236,33⟩,
    ⟨436,269,67⟩,⟨135,324,22⟩,⟨157,324,179⟩,⟨336,336,167⟩,
    ⟨0,346,157⟩][i]

theorem certificate : Certificate pieces 503 503 := by
  unfold Certificate CheckAt
  decide +kernel

def rectangle := fromGrid pieces 503 503 (by decide) certificate

theorem perfect : rectangle.Perfect := by
  apply grid_perfect
  unfold DistinctSizes
  decide +kernel

theorem dimensions : rectangle.order = 25 ∧ rectangle.width = 503 ∧ rectangle.height = 503 ∧
    rectangle.IsSquare := by
  norm_num [rectangle,fromGrid,Squared.order,Squared.IsSquare]

theorem simple : rectangle.Simple := by
  apply grid_simple
  unfold CornerTest
  decide +kernel

noncomputable def scaled := rectangle.scale (show (0 : ℝ) < 112 / 503 by norm_num)

theorem scaled_dimensions : scaled.order = 25 ∧ scaled.width = 112 ∧ scaled.height = 112 ∧
    scaled.Perfect := by
  have p := perfect.scale (show (0 : ℝ) < 112 / 503 by norm_num)
  refine ⟨dimensions.1,?_,?_,p⟩ <;>
    norm_num [scaled,Squared.scale,dimensions.2.1,dimensions.2.2.1]

end Wilson25

end Xu
