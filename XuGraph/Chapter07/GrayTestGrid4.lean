import XuGraph.Chapter07.GrayAnchored

namespace Xu
open Finset
section
namespace Flags.Cubic
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

theorem test12_5 : trial wires12 P5 0 (Multiplicative.ofAdd 1)
    [(4,8,10),(6,3,10),(6,8,10),(6,7,10),(8,10,11)] [] = true := by
  decide +kernel

theorem reject12_5 : wires12.Excluded (Phase 5) :=
  five_anchor.reject wires12_sound P5_checked test12_5

theorem test13_5 : trial wires13 P5 0 (Multiplicative.ofAdd 1)
    [(4,8,10),(4,6,8),(4,2,8),(6,8,11),(6,2,3),(6,5,10),(8,2,10)] [] = true := by
  decide +kernel

theorem reject13_5 : wires13.Excluded (Phase 5) :=
  five_anchor.reject wires13_sound P5_checked test13_5

end Flags.Cubic

end
end Xu
