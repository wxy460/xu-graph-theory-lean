import XuGraph.Chapter03.ShortPlaneTree

namespace Xu.UGraph.ShortPlane

def tree7 : Evidence :=
  .split 1 5 [0] [
    .circle [1,6,5,4,3,2],
    .split 1 3 [0] [
      .circle [1,6,5,4,3,2],
      .circle [3,2,1,6,5,4],
      .split 1 3 [2] [
        .circle [1,6,5,4,3,2],
        .circle [1,6,5,4,2,3],
        .split 1 5 [0,2,3,4] [
          .circle [1,2,3,4,5,6],
          .circle [1,2,6,5,4,3],
          .blocks ![[0],[2],[6]] ![[1],[3],[5]],
          .circle [1,2,3,4,6,5]],
        .circle [1,2,6,5,4,3]],
      .circle [1,2,3,4,5,6]],
    .split 1 4 [0] [
      .circle [1,6,5,4,3,2],
      .circle [3,2,1,6,5,4],
      .circle [4,3,2,1,6,5],
      .circle [1,2,3,4,5,6]],
    .circle [1,2,3,4,5,6]]

set_option maxHeartbeats 12000000 in
theorem verifies7 : accepts 7 5 (frame 7) tree7 := by decide +kernel

theorem checked7 : Checked 7 := ⟨_,_,verifies7⟩

end Xu.UGraph.ShortPlane
