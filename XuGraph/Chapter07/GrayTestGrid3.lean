import XuGraph.Chapter07.GrayAnchored

namespace Xu
open Finset
section
namespace Flags.Cubic
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

def left11_5 : List (List (Phase 5)) :=
  [[Multiplicative.ofAdd 1,Multiplicative.ofAdd 2,Multiplicative.ofAdd 2,Multiplicative.ofAdd 1,Multiplicative.ofAdd 3,1,1,1,1,1,1,1],
   [Multiplicative.ofAdd 1,Multiplicative.ofAdd 2,Multiplicative.ofAdd 2,Multiplicative.ofAdd 4,Multiplicative.ofAdd 2,1,1,1,1,1,1,1],
   [Multiplicative.ofAdd 1,Multiplicative.ofAdd 2,Multiplicative.ofAdd 3,Multiplicative.ofAdd 1,Multiplicative.ofAdd 1,1,1,1,1,1,1,1],
   [Multiplicative.ofAdd 1,Multiplicative.ofAdd 2,Multiplicative.ofAdd 3,Multiplicative.ofAdd 4,1,1,1,1,1,1,1,1],
   [Multiplicative.ofAdd 1,Multiplicative.ofAdd 3,Multiplicative.ofAdd 2,Multiplicative.ofAdd 1,Multiplicative.ofAdd 1,1,1,1,1,1,1,1],
   [Multiplicative.ofAdd 1,Multiplicative.ofAdd 3,Multiplicative.ofAdd 2,Multiplicative.ofAdd 4,1,1,1,1,1,1,1,1],
   [Multiplicative.ofAdd 1,Multiplicative.ofAdd 3,Multiplicative.ofAdd 3,Multiplicative.ofAdd 1,Multiplicative.ofAdd 4,1,1,1,1,1,1,1],
   [Multiplicative.ofAdd 1,Multiplicative.ofAdd 3,Multiplicative.ofAdd 3,Multiplicative.ofAdd 4,Multiplicative.ofAdd 3,1,1,1,1,1,1,1]]

theorem test11_5 : trial wires11 P5 0 (Multiplicative.ofAdd 1)
    [(6,8,9),(8,2,9),(8,10,11)] left11_5 = true := by
  decide +kernel

end Flags.Cubic

end
end Xu
