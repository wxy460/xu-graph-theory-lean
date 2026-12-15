import XuGraph.Chapter07.GrayCollapse
import XuGraph.Chapter07.GrayTestGrid0
import XuGraph.Chapter07.GrayTestGrid3

namespace Xu
open Finset
section
namespace Flags.Cubic
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

def shear5 (a : ZMod 5) (x : Phase 5) := Multiplicative.ofAdd (a * x.toAdd)

def reasons8_5 : List (Witness (Fin 12) (Phase 5)) :=
  [.split (fun x => decide (x = 1)) (Multiplicative.ofAdd 1)]

theorem checked8_5 : Witness.verify wires8.toLayout left8_5 reasons8_5 = true := by
  decide +kernel

theorem reject8_5 : wires8.Excluded (Phase 5) := by
  intro V W _ _ R h a
  exact Witness.verified h checked8_5
    (five_anchor.survive h wires8_sound P5_checked a test8_5)

def reasons11_5 : List (Witness (Fin 12) (Phase 5)) :=
  [.swap ![0,2,1,3,6,5,4,9,10,7,8,11] (shear5 4)
      ![1,Multiplicative.ofAdd 4,Multiplicative.ofAdd 4,Multiplicative.ofAdd 2,Multiplicative.ofAdd 3,Multiplicative.ofAdd 3,Multiplicative.ofAdd 3,Multiplicative.ofAdd 1,Multiplicative.ofAdd 1,Multiplicative.ofAdd 1,Multiplicative.ofAdd 1,Multiplicative.ofAdd 1],
   .swap ![0,2,1,3,6,5,4,9,10,7,8,11] (shear5 4)
      ![1,Multiplicative.ofAdd 4,Multiplicative.ofAdd 4,1,Multiplicative.ofAdd 4,Multiplicative.ofAdd 4,Multiplicative.ofAdd 4,Multiplicative.ofAdd 1,Multiplicative.ofAdd 1,Multiplicative.ofAdd 1,Multiplicative.ofAdd 1,Multiplicative.ofAdd 1],
   .swap ![0,9,7,3,6,5,4,2,10,1,8,11] (shear5 4)
      ![1,Multiplicative.ofAdd 1,Multiplicative.ofAdd 3,Multiplicative.ofAdd 1,Multiplicative.ofAdd 2,Multiplicative.ofAdd 2,Multiplicative.ofAdd 2,Multiplicative.ofAdd 3,Multiplicative.ofAdd 1,Multiplicative.ofAdd 1,Multiplicative.ofAdd 1,Multiplicative.ofAdd 1],
   .swap ![0,9,7,3,6,5,4,2,10,1,8,11] (shear5 4)
      ![1,Multiplicative.ofAdd 1,Multiplicative.ofAdd 3,Multiplicative.ofAdd 4,Multiplicative.ofAdd 3,Multiplicative.ofAdd 3,Multiplicative.ofAdd 3,Multiplicative.ofAdd 3,Multiplicative.ofAdd 1,Multiplicative.ofAdd 1,Multiplicative.ofAdd 1,Multiplicative.ofAdd 1],
   .swap ![0,9,7,3,6,5,4,2,10,1,8,11] (shear5 4)
      ![1,Multiplicative.ofAdd 1,Multiplicative.ofAdd 4,Multiplicative.ofAdd 2,Multiplicative.ofAdd 3,Multiplicative.ofAdd 3,Multiplicative.ofAdd 3,Multiplicative.ofAdd 4,Multiplicative.ofAdd 1,Multiplicative.ofAdd 1,Multiplicative.ofAdd 1,Multiplicative.ofAdd 1],
   .swap ![0,9,7,3,6,5,4,2,10,1,8,11] (shear5 4)
      ![1,Multiplicative.ofAdd 1,Multiplicative.ofAdd 4,1,Multiplicative.ofAdd 4,Multiplicative.ofAdd 4,Multiplicative.ofAdd 4,Multiplicative.ofAdd 4,Multiplicative.ofAdd 1,Multiplicative.ofAdd 1,Multiplicative.ofAdd 1,Multiplicative.ofAdd 1],
   .swap ![0,2,1,3,6,5,4,9,10,7,8,11] (shear5 4)
      ![1,Multiplicative.ofAdd 3,Multiplicative.ofAdd 3,Multiplicative.ofAdd 1,Multiplicative.ofAdd 2,Multiplicative.ofAdd 2,Multiplicative.ofAdd 2,Multiplicative.ofAdd 1,Multiplicative.ofAdd 1,Multiplicative.ofAdd 1,Multiplicative.ofAdd 1,Multiplicative.ofAdd 1],
   .swap ![0,2,1,3,6,5,4,9,10,7,8,11] (shear5 4)
      ![1,Multiplicative.ofAdd 3,Multiplicative.ofAdd 3,Multiplicative.ofAdd 4,Multiplicative.ofAdd 3,Multiplicative.ofAdd 3,Multiplicative.ofAdd 3,Multiplicative.ofAdd 1,Multiplicative.ofAdd 1,Multiplicative.ofAdd 1,Multiplicative.ofAdd 1,Multiplicative.ofAdd 1]]

theorem checked11_5 : Witness.verify wires11.toLayout left11_5 reasons11_5 = true := by
  decide +kernel

theorem reject11_5 : wires11.Excluded (Phase 5) := by
  intro V W _ _ R h a
  exact Witness.verified h checked11_5
    (five_anchor.survive h wires11_sound P5_checked a test11_5)

end Flags.Cubic

end
end Xu
