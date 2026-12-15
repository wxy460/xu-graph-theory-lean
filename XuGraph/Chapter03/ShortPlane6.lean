import XuGraph.Chapter03.ShortPlaneTree

namespace Xu.UGraph.ShortPlane

def tree6 : Evidence :=
  .split 1 4 [0] [
    .circle [1,5,4,3,2],
    .split 1 3 [0,2] [
      .circle [3,2,1,5,4],
      .circle [1,2,3,4,5],
      .circle [1,5,4,2,3],
      .circle [1,2,5,4,3]],
    .circle [1,2,3,4,5]]

set_option maxHeartbeats 12000000 in
theorem verifies6 : accepts 6 3 (frame 6) tree6 := by decide +kernel

theorem checked6 : Checked 6 := ⟨_,_,verifies6⟩

end Xu.UGraph.ShortPlane
