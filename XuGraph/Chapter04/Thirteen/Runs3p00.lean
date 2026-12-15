import XuGraph.Chapter04.ThirteenSets
import XuGraph.Chapter04.LevelRuns

namespace Xu.Tiling.Thirteen
open LevelSearch LevelSearch.Quick
set_option Elab.async false
set_option maxHeartbeats 180000000
set_option maxRecDepth 16384

def data3_0 : ℕ :=
  0x0

theorem checked3_0 :
    confirmed kept 3 (collect 13 3 2 0 0 1) data3_0 0 := by
  decide +kernel

end Xu.Tiling.Thirteen
