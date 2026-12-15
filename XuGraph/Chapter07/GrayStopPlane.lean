import XuGraph.Chapter07.GrayCollapse
import XuGraph.Chapter07.GrayTestPlaneA
import XuGraph.Chapter07.GrayTestPlaneB

namespace Xu
open Finset
section
namespace Flags.Cubic
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

def shear3 (a b x : Plane) := a ^ x.1.toAdd.val * b ^ x.2.toAdd.val

def reasons0_33 : List (Witness (Fin 4) Plane) :=
  [.split (fun x => decide (x.2 = 1)) (pair3 0 1),
   .swap ![0,2,1,3] (shear3 (pair3 2 0) (pair3 1 1))
      ![1,pair3 1 0,pair3 1 0,pair3 1 0],
   .swap ![0,2,1,3] (shear3 (pair3 2 0) (pair3 2 1))
      ![1,pair3 1 0,pair3 1 0,pair3 1 0],
   .swap ![0,2,1,3] (shear3 (pair3 2 0) (pair3 1 1))
      ![1,pair3 1 0,pair3 1 0,pair3 1 0],
   .swap ![0,2,1,3] (shear3 (pair3 2 0) (pair3 0 1))
      ![1,pair3 1 0,pair3 1 0,pair3 1 0],
   .swap ![0,2,1,3] (shear3 (pair3 2 0) (pair3 2 1))
      ![1,pair3 1 0,pair3 1 0,pair3 1 0],
   .swap ![0,2,1,3] (shear3 (pair3 2 0) (pair3 0 1))
      ![1,pair3 1 0,pair3 1 0,pair3 1 0]]

theorem checked0_33 : Witness.verify wires0.toLayout left0_33 reasons0_33 = true := by
  decide +kernel

theorem reject0_33 : wires0.Excluded Plane := by
  intro V W _ _ R h a
  exact Witness.verified h checked0_33
    (plane_anchor.survive h wires0_sound P33_checked a test0_33)

def reasons1_33 : List (Witness (Fin 5) Plane) :=
  [.swap ![2,3,0,1,4] (shear3 (pair3 1 1) (pair3 1 2))
      ![1,1,1,1,1],
   .swap ![2,3,0,1,4] (shear3 (pair3 1 2) (pair3 2 2))
      ![1,1,1,1,1],
   .swap ![2,3,0,1,4] (shear3 (pair3 0 2) (pair3 1 0))
      ![1,1,1,1,1],
   .swap ![2,3,0,1,4] (shear3 (pair3 1 2) (pair3 2 2))
      ![1,1,1,1,1],
   .swap ![2,3,0,1,4] (shear3 (pair3 0 2) (pair3 1 0))
      ![1,1,1,1,1],
   .swap ![2,3,0,1,4] (shear3 (pair3 1 1) (pair3 1 2))
      ![1,1,1,1,1]]

theorem checked1_33 : Witness.verify wires1.toLayout left1_33 reasons1_33 = true := by
  decide +kernel

theorem reject1_33 : wires1.Excluded Plane := by
  intro V W _ _ R h a
  exact Witness.verified h checked1_33
    (plane_anchor.survive h wires1_sound P33_checked a test1_33)

def reasons4_33 : List (Witness (Fin 7) Plane) :=
  [.split (fun x => decide (x.2 = 1)) (pair3 0 1),
   .swap ![6,1,3,2,5,4,0] (shear3 (pair3 1 0) (pair3 2 2))
      ![1,pair3 2 2,pair3 2 0,1,pair3 2 0,1,pair3 2 0],
   .swap ![6,1,3,2,5,4,0] (shear3 (pair3 1 0) (pair3 2 2))
      ![1,pair3 2 2,pair3 2 0,1,pair3 2 0,1,pair3 2 0],
   .swap ![6,1,3,2,5,4,0] (shear3 (pair3 1 0) (pair3 0 2))
      ![1,pair3 1 2,pair3 2 0,1,pair3 2 0,1,pair3 2 0],
   .swap ![6,1,3,2,5,4,0] (shear3 (pair3 1 0) (pair3 0 2))
      ![1,pair3 1 2,pair3 2 0,1,pair3 2 0,1,pair3 2 0],
   .swap ![6,1,3,2,5,4,0] (shear3 (pair3 1 0) (pair3 1 2))
      ![1,pair3 0 2,pair3 2 0,1,pair3 2 0,1,pair3 2 0],
   .swap ![6,1,3,2,5,4,0] (shear3 (pair3 1 0) (pair3 1 2))
      ![1,pair3 0 2,pair3 2 0,1,pair3 2 0,1,pair3 2 0],
   .swap ![6,1,3,2,5,4,0] (shear3 (pair3 1 0) (pair3 1 2))
      ![1,pair3 2 1,pair3 2 0,1,pair3 2 0,1,pair3 2 0],
   .swap ![6,1,3,2,5,4,0] (shear3 (pair3 1 0) (pair3 1 2))
      ![1,pair3 2 1,pair3 2 0,1,pair3 2 0,1,pair3 2 0],
   .swap ![6,1,3,2,5,4,0] (shear3 (pair3 1 0) (pair3 0 2))
      ![1,pair3 1 1,pair3 2 0,1,pair3 2 0,1,pair3 2 0],
   .swap ![6,1,3,2,5,4,0] (shear3 (pair3 1 0) (pair3 0 2))
      ![1,pair3 1 1,pair3 2 0,1,pair3 2 0,1,pair3 2 0],
   .swap ![6,1,3,2,5,4,0] (shear3 (pair3 1 0) (pair3 2 2))
      ![1,pair3 0 1,pair3 2 0,1,pair3 2 0,1,pair3 2 0],
   .swap ![6,1,3,2,5,4,0] (shear3 (pair3 1 0) (pair3 2 2))
      ![1,pair3 0 1,pair3 2 0,1,pair3 2 0,1,pair3 2 0]]

theorem checked4_33 : Witness.verify wires4.toLayout left4_33 reasons4_33 = true := by
  decide +kernel

theorem reject4_33 : wires4.Excluded Plane := by
  intro V W _ _ R h a
  exact Witness.verified h checked4_33
    (plane_anchor.survive h wires4_sound P33_checked a test4_33)

def reasons5_33 : List (Witness (Fin 8) Plane) :=
  [.split (fun x => decide (x.2 = 1)) (pair3 0 1),
   .swap ![0,3,4,1,2,6,5,7] (shear3 (pair3 2 0) (pair3 1 1))
      ![1,pair3 1 0,pair3 1 0,pair3 1 0,pair3 1 0,pair3 1 0,pair3 1 0,pair3 1 0],
   .swap ![0,3,4,1,2,6,5,7] (shear3 (pair3 2 0) (pair3 2 1))
      ![1,pair3 1 0,pair3 1 0,pair3 1 0,pair3 1 0,pair3 1 0,pair3 1 0,pair3 1 0],
   .swap ![0,3,4,1,2,6,5,7] (shear3 (pair3 2 0) (pair3 1 1))
      ![1,pair3 1 0,pair3 1 0,pair3 1 0,pair3 1 0,pair3 1 0,pair3 1 0,pair3 1 0],
   .swap ![0,3,4,1,2,6,5,7] (shear3 (pair3 2 0) (pair3 0 1))
      ![1,pair3 1 0,pair3 1 0,pair3 1 0,pair3 1 0,pair3 1 0,pair3 1 0,pair3 1 0],
   .swap ![0,3,4,1,2,6,5,7] (shear3 (pair3 2 0) (pair3 2 1))
      ![1,pair3 1 0,pair3 1 0,pair3 1 0,pair3 1 0,pair3 1 0,pair3 1 0,pair3 1 0],
   .swap ![0,3,4,1,2,6,5,7] (shear3 (pair3 2 0) (pair3 0 1))
      ![1,pair3 1 0,pair3 1 0,pair3 1 0,pair3 1 0,pair3 1 0,pair3 1 0,pair3 1 0]]

theorem checked5_33 : Witness.verify wires5.toLayout left5_33 reasons5_33 = true := by
  decide +kernel

theorem reject5_33 : wires5.Excluded Plane := by
  intro V W _ _ R h a
  exact Witness.verified h checked5_33
    (plane_anchor.survive h wires5_sound P33_checked a test5_33)

end Flags.Cubic

end
end Xu
