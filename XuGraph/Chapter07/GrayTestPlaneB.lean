import XuGraph.Chapter07.GrayAnchored

namespace Xu
open Finset
section
namespace Flags.Cubic
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

def left4_33 : List (List Plane) :=
  [[pair3 1 0,pair3 1 0,pair3 1 0,pair3 1 0,1,1,1],
   [pair3 1 0,pair3 0 1,pair3 0 1,pair3 1 1,1,1,1],
   [pair3 1 0,pair3 0 1,pair3 1 1,pair3 0 1,1,1,1],
   [pair3 1 0,pair3 1 1,pair3 1 1,pair3 2 1,1,1,1],
   [pair3 1 0,pair3 1 1,pair3 2 1,pair3 1 1,1,1,1],
   [pair3 1 0,pair3 2 1,pair3 0 1,pair3 2 1,1,1,1],
   [pair3 1 0,pair3 2 1,pair3 2 1,pair3 0 1,1,1,1],
   [pair3 1 0,pair3 0 2,pair3 0 1,pair3 2 1,1,1,1],
   [pair3 1 0,pair3 0 2,pair3 2 1,pair3 0 1,1,1,1],
   [pair3 1 0,pair3 1 2,pair3 1 1,pair3 2 1,1,1,1],
   [pair3 1 0,pair3 1 2,pair3 2 1,pair3 1 1,1,1,1],
   [pair3 1 0,pair3 2 2,pair3 0 1,pair3 1 1,1,1,1],
   [pair3 1 0,pair3 2 2,pair3 1 1,pair3 0 1,1,1,1]]

theorem test4_33 : trial wires4 P33 0 (pair3 1 0)
    [(4,3,5),(6,1,6),(6,0,5)] left4_33 = true := by
  decide +kernel

def left5_33 : List (List Plane) :=
  [[pair3 1 0,pair3 1 0,pair3 1 0,pair3 1 0,pair3 1 0,1,1,1],
   [pair3 1 0,pair3 0 1,pair3 0 1,pair3 1 1,pair3 1 1,1,1,1],
   [pair3 1 0,pair3 0 1,pair3 0 1,pair3 2 1,pair3 2 1,1,1,1],
   [pair3 1 0,pair3 1 1,pair3 1 1,pair3 0 1,pair3 0 1,1,1,1],
   [pair3 1 0,pair3 1 1,pair3 1 1,pair3 2 1,pair3 2 1,1,1,1],
   [pair3 1 0,pair3 2 1,pair3 2 1,pair3 0 1,pair3 0 1,1,1,1],
   [pair3 1 0,pair3 2 1,pair3 2 1,pair3 1 1,pair3 1 1,1,1,1]]

theorem test5_33 : trial wires5 P33 0 (pair3 1 0)
    [(4,4,7),(6,3,6),(6,2,7),(6,6,7),(8,4,7)] left5_33 = true := by
  decide +kernel

end Flags.Cubic

end
end Xu
