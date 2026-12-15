import XuGraph.Chapter07.GrayAnchored

namespace Xu
open Finset
section
namespace Flags.Cubic
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

theorem test6_33 : trial wires6 P33 0 (pair3 1 0)
    [(4,6,7),(4,2,6),(6,2,7),(6,1,6)] [] = true := by
  decide +kernel

theorem reject6_33 : wires6.Excluded Plane :=
  plane_anchor.reject wires6_sound P33_checked test6_33

theorem test7_33 : trial wires7 P33 0 (pair3 1 0)
    [(4,4,6),(4,2,6),(6,4,7),(6,3,4)] [] = true := by
  decide +kernel

theorem reject7_33 : wires7.Excluded Plane :=
  plane_anchor.reject wires7_sound P33_checked test7_33

end Flags.Cubic

end
end Xu
