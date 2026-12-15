import XuGraph.Chapter07.GrayAnchored

namespace Xu
open Finset
section
namespace Flags.Cubic
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

theorem test9_5 : trial wires9 P5 0 (Multiplicative.ofAdd 1)
    [(4,8,10),(4,6,10),(4,4,10),(6,3,4),(6,2,5),(6,1,4)] [] = true := by
  decide +kernel

theorem reject9_5 : wires9.Excluded (Phase 5) :=
  five_anchor.reject wires9_sound P5_checked test9_5

end Flags.Cubic

end
end Xu
