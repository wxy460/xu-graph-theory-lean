import XuGraph.Chapter07.GrayCollapse
import XuGraph.Chapter07.GrayTestCyclic

namespace Xu
open Finset
section
namespace Flags.Cubic
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

def reasons0_9 : List (Witness (Fin 4) (Phase 9)) :=
  [.split (fun x => decide (x.toAdd.val % 3 = 0)) (Multiplicative.ofAdd 1),
   .split (fun x => decide (x.toAdd.val % 3 = 0)) (Multiplicative.ofAdd 1)]

theorem checked0_9 : Witness.verify wires0.toLayout left0_9 reasons0_9 = true := by
  decide +kernel

theorem reject0_9 : wires0.Excluded (Phase 9) := by
  intro V W _ _ R h a
  exact Witness.verified h checked0_9
    (runTest_spec h wires0_sound P9_checked a test0_9)

def reasons4_9 : List (Witness (Fin 7) (Phase 9)) :=
  [.split (fun x => decide (x.toAdd.val % 3 = 0)) (Multiplicative.ofAdd 1),
   .split (fun x => decide (x.toAdd.val % 3 = 0)) (Multiplicative.ofAdd 1)]

theorem checked4_9 : Witness.verify wires4.toLayout left4_9 reasons4_9 = true := by
  decide +kernel

theorem reject4_9 : wires4.Excluded (Phase 9) := by
  intro V W _ _ R h a
  exact Witness.verified h checked4_9
    (runTest_spec h wires4_sound P9_checked a test4_9)

def reasons5_9 : List (Witness (Fin 8) (Phase 9)) :=
  [.split (fun x => decide (x.toAdd.val % 3 = 0)) (Multiplicative.ofAdd 1),
   .split (fun x => decide (x.toAdd.val % 3 = 0)) (Multiplicative.ofAdd 1)]

theorem checked5_9 : Witness.verify wires5.toLayout left5_9 reasons5_9 = true := by
  decide +kernel

theorem reject5_9 : wires5.Excluded (Phase 9) := by
  intro V W _ _ R h a
  exact Witness.verified h checked5_9
    (runTest_spec h wires5_sound P9_checked a test5_9)

end Flags.Cubic

end
end Xu
