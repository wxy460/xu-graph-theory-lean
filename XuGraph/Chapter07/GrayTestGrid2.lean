import XuGraph.Chapter07.GrayAnchored

namespace Xu
open Finset
section
namespace Flags.Cubic
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

theorem test10_5 : trial wires10 P5 0 (Multiplicative.ofAdd 1)
    [(6,0,11),(6,7,10),(6,1,11)] [] = true := by
  decide +kernel

theorem reject10_5 : wires10.Excluded (Phase 5) :=
  five_anchor.reject wires10_sound P5_checked test10_5

end Flags.Cubic

end
end Xu
