import XuGraph.Chapter03.ShortPlaneTree

namespace Xu.UGraph.ShortPlane

def tree5 : Evidence :=
  .split 1 3 [0] [
    .circle [1,4,3,2],
    .circle [1,2,3,4]]

set_option maxHeartbeats 12000000 in
theorem verifies5 : accepts 5 2 (frame 5) tree5 := by decide +kernel

theorem checked5 : Checked 5 := ⟨_,_,verifies5⟩

end Xu.UGraph.ShortPlane
