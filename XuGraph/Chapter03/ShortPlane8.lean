import XuGraph.Chapter03.ShortPlaneTree

namespace Xu.UGraph.ShortPlane

def tree8 : Evidence :=
  .split 1 6 [0] [
    .circle [1,7,6,5,4,3,2],
    .split 1 3 [0] [
      .circle [1,7,6,5,4,3,2],
      .circle [3,2,1,7,6,5,4],
      .split 1 3 [2] [
        .circle [1,7,6,5,4,3,2],
        .circle [1,7,6,5,4,2,3],
        .split 1 5 [0,2,3,4] [
          .circle [3,4,5,2,1,7,6],
          .circle [1,2,3,4,5,6,7],
          .circle [1,7,6,2,3,4,5],
          .circle [1,2,7,6,5,4,3],
          .blocks ![[0],[2],[7,6]] ![[1],[3],[5]],
          .blocks ![[0],[2],[6,7]] ![[1],[3],[5]],
          .circle [1,7,6,4,3,2,5],
          .circle [1,2,3,4,7,6,5]],
        .circle [1,7,6,2,3,4,5],
        .circle [1,2,7,6,5,4,3]],
      .split 1 3 [2] [
        .circle [1,7,6,5,4,3,2],
        .circle [1,7,6,5,4,2,3],
        .circle [3,4,5,2,1,7,6],
        .split 1 6 [0,2,3,4,5] [
          .circle [1,2,3,4,5,6,7],
          .circle [1,2,7,6,5,4,3],
          .blocks ![[0],[2],[7]] ![[1],[3],[6]],
          .circle [1,7,4,5,6,2,3],
          .circle [1,2,3,4,5,7,6]],
        .circle [1,2,7,6,5,4,3]],
      .circle [1,2,3,4,5,6,7]],
    .split 1 4 [0] [
      .circle [1,7,6,5,4,3,2],
      .circle [3,2,1,7,6,5,4],
      .circle [4,3,2,1,7,6,5],
      .split 4 6 [5] [
        .circle [4,3,2,1,7,6,5],
        .split 1 4 [2,3] [
          .circle [1,7,6,5,4,3,2],
          .circle [1,7,6,5,2,3,4],
          .blocks ![[0],[3,2],[5]] ![[1],[4],[6]],
          .circle [1,5,4,3,2,7,6],
          .circle [3,2,1,7,6,5,4],
          .circle [4,5,3,2,1,7,6],
          .blocks ![[0],[2,3],[5]] ![[1],[4],[6]],
          .circle [1,2,3,7,6,5,4]],
        .circle [1,7,6,5,2,3,4],
        .circle [4,5,3,2,1,7,6],
        .circle [1,2,3,4,5,7,6]],
      .circle [1,2,3,4,5,6,7]],
    .split 1 5 [0] [
      .circle [1,7,6,5,4,3,2],
      .split 1 3 [2] [
        .circle [1,7,6,5,4,3,2],
        .circle [1,7,6,5,4,2,3],
        .split 1 5 [0,2,3,4] [
          .circle [3,4,5,2,1,7,6],
          .circle [1,2,3,4,5,6,7],
          .circle [1,7,6,2,3,4,5],
          .circle [1,2,7,6,5,4,3],
          .blocks ![[0],[2],[7,6]] ![[1],[3],[5]],
          .blocks ![[0],[2],[6,7]] ![[1],[3],[5]],
          .circle [1,7,6,4,3,2,5],
          .circle [1,2,3,4,7,6,5]],
        .circle [1,7,6,2,3,4,5],
        .circle [1,2,7,6,5,4,3]],
      .circle [4,3,2,1,7,6,5],
      .circle [5,4,3,2,1,7,6],
      .circle [1,2,3,4,5,6,7]],
    .circle [1,2,3,4,5,6,7]]

set_option maxHeartbeats 12000000 in
theorem verifies8 : accepts 8 5 (frame 8) tree8 := by decide +kernel

theorem checked8 : Checked 8 := ⟨_,_,verifies8⟩

end Xu.UGraph.ShortPlane
