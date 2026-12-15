import XuGraph.Chapter07.GrayAnchored

namespace Xu
open Finset
section
namespace Flags.Cubic
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

def left0_9 : List (List (Phase 9)) :=
  [[Multiplicative.ofAdd 3,Multiplicative.ofAdd 3,Multiplicative.ofAdd 3,1],
   [Multiplicative.ofAdd 6,Multiplicative.ofAdd 3,Multiplicative.ofAdd 3,1]]

theorem test0_9 : runTest wires0 P9
    [(6,2,3)] left0_9 = true := by
  decide +kernel

theorem test1_9 : runTest wires1 P9
    [(4,3,4)] [] = true := by
  decide +kernel

theorem reject1_9 : wires1.Excluded (Phase 9) :=
  no_survivor wires1_sound P9_checked test1_9

theorem test2_9 : runTest wires2 P9
    [(4,3,6)] [] = true := by
  decide +kernel

theorem reject2_9 : wires2.Excluded (Phase 9) :=
  no_survivor wires2_sound P9_checked test2_9

theorem test3_9 : runTest wires3 P9
    [(4,5,6),(4,4,5),(6,3,5),(8,4,6)] [] = true := by
  decide +kernel

theorem reject3_9 : wires3.Excluded (Phase 9) :=
  no_survivor wires3_sound P9_checked test3_9

def left4_9 : List (List (Phase 9)) :=
  [[Multiplicative.ofAdd 3,Multiplicative.ofAdd 3,Multiplicative.ofAdd 3,Multiplicative.ofAdd 3,1,1,1],
   [Multiplicative.ofAdd 6,Multiplicative.ofAdd 6,Multiplicative.ofAdd 3,Multiplicative.ofAdd 3,1,1,1]]

theorem test4_9 : runTest wires4 P9
    [(4,3,5),(6,1,6)] left4_9 = true := by
  decide +kernel

def left5_9 : List (List (Phase 9)) :=
  [[Multiplicative.ofAdd 3,Multiplicative.ofAdd 3,Multiplicative.ofAdd 3,Multiplicative.ofAdd 3,Multiplicative.ofAdd 3,1,1,1],
   [Multiplicative.ofAdd 6,Multiplicative.ofAdd 3,Multiplicative.ofAdd 3,Multiplicative.ofAdd 3,Multiplicative.ofAdd 3,1,1,1]]

theorem test5_9 : runTest wires5 P9
    [(4,4,7),(6,3,7)] left5_9 = true := by
  decide +kernel

theorem test6_9 : runTest wires6 P9
    [(4,2,6)] [] = true := by
  decide +kernel

theorem reject6_9 : wires6.Excluded (Phase 9) :=
  no_survivor wires6_sound P9_checked test6_9

theorem test7_9 : runTest wires7 P9
    [(4,4,6)] [] = true := by
  decide +kernel

theorem reject7_9 : wires7.Excluded (Phase 9) :=
  no_survivor wires7_sound P9_checked test7_9

end Flags.Cubic

end
end Xu
