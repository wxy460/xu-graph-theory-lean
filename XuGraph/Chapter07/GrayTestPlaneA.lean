import XuGraph.Chapter07.GrayAnchored

namespace Xu
open Finset
section
namespace Flags.Cubic
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

def left0_33 : List (List Plane) :=
  [[pair3 1 0,pair3 1 0,pair3 1 0,1],
   [pair3 1 0,pair3 0 1,pair3 1 1,1],
   [pair3 1 0,pair3 0 1,pair3 2 1,1],
   [pair3 1 0,pair3 1 1,pair3 0 1,1],
   [pair3 1 0,pair3 1 1,pair3 2 1,1],
   [pair3 1 0,pair3 2 1,pair3 0 1,1],
   [pair3 1 0,pair3 2 1,pair3 1 1,1]]

theorem test0_33 : trial wires0 P33 0 (pair3 1 0)
    [(4,1,2),(6,2,3)] left0_33 = true := by
  decide +kernel

def left1_33 : List (List Plane) :=
  [[pair3 1 0,pair3 0 1,pair3 1 1,pair3 2 1,1],
   [pair3 1 0,pair3 0 1,pair3 2 1,pair3 1 1,1],
   [pair3 1 0,pair3 1 1,pair3 0 1,pair3 2 1,1],
   [pair3 1 0,pair3 1 1,pair3 2 1,pair3 0 1,1],
   [pair3 1 0,pair3 2 1,pair3 0 1,pair3 1 1,1],
   [pair3 1 0,pair3 2 1,pair3 1 1,pair3 0 1,1]]

theorem test1_33 : trial wires1 P33 0 (pair3 1 0)
    [(4,3,4),(4,1,4),(6,2,3),(6,3,4)] left1_33 = true := by
  decide +kernel

theorem test2_33 : trial wires2 P33 0 (pair3 1 0)
    [(4,3,6),(4,1,6),(6,2,3),(6,0,1),(8,3,6)] [] = true := by
  decide +kernel

theorem reject2_33 : wires2.Excluded Plane :=
  plane_anchor.reject wires2_sound P33_checked test2_33

theorem test3_33 : trial wires3 P33 0 (pair3 1 0)
    [(4,5,6),(4,4,5),(6,3,6)] [] = true := by
  decide +kernel

theorem reject3_33 : wires3.Excluded Plane :=
  plane_anchor.reject wires3_sound P33_checked test3_33

end Flags.Cubic

end
end Xu
