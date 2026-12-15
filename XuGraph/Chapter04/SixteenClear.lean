import XuGraph.Chapter04.SixteenInside9019
import XuGraph.Chapter04.SixteenInside9719

namespace Xu.Tiling.Sixteen
open LevelSearch LevelSearch.Reduced LevelSearch.AxisIndex

set_option maxHeartbeats 230000000
set_option maxRecDepth 32768
set_option Elab.async false

theorem cleared : Cleared file 16 9019 10275 :=
  cleared_combine 9719 kept9019 <|
  kept9719

end Xu.Tiling.Sixteen
