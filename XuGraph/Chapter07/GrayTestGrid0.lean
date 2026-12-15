import XuGraph.Chapter07.GrayAnchored

namespace Xu
open Finset
section
namespace Flags.Cubic
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

def left8_5 : List (List (Phase 5)) :=
  [[1,1,1,1,1,1,1,1,1,1,1,1]]

theorem test8_5 : trial wires8 P5 0 (Multiplicative.ofAdd 1)
    [(4,8,10),(4,4,10),(4,9,11),(6,7,10),(6,5,11),(6,6,10),(6,8,11),(8,9,11),(8,10,11)] left8_5 = true := by
  decide +kernel

end Flags.Cubic

end
end Xu
