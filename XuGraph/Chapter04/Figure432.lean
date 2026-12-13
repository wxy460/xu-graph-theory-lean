import XuGraph.Chapter04.RectangleFlows
import XuGraph.Chapter03.GridDrawing
import XuGraph.Chapter03.NeighborCycles

namespace Xu.Figure432
open MatrixExamples
set_option maxHeartbeats 6000000
set_option maxRecDepth 6000

def ends : Option (Fin 9) → Fin 6 × Fin 6
  | none => (0,2)
  | some i => six.ends i

def pos : Fin 6 → Grid.Point := ![(1,62),(27,31),(7,0),(42,31),(73,49),(69,6)]

abbrev G := Grid.graph ends

theorem valid : Grid.test ends pos := by decide +kernel

theorem planar : G.Simple ∧ G.Planar := ⟨Grid.simple valid,(Grid.straight valid).planar⟩

def tour : List (Option (Fin 9) × Fin 6) :=
  [(some 0,1),(some 7,2),(some 4,3),(some 5,5),(some 3,4),(some 1,0)]

def rings : Fin 6 → Fin 6 × List (Option (Fin 9) × Fin 6) :=
  ![(1,[(some 7,2),(some 6,5),(some 3,4),(some 2,3),(some 8,1)]),
    (0,[(none,2),(some 4,3),(some 2,4),(some 1,0)]),
    (0,[(some 0,1),(some 8,3),(some 5,5),(some 3,4),(some 1,0)]),
    (0,[(some 0,1),(some 7,2),(some 6,5),(some 3,4),(some 1,0)]),
    (0,[(some 0,1),(some 8,3),(some 5,5),(some 6,2),(none,0)]),
    (0,[(none,2),(some 4,3),(some 2,4),(some 1,0)])]

theorem connected : G.Connected :=
  Rim.connected_check G 0 tour (by decide +kernel) (by decide +kernel)

theorem three : G.ThreeConnected := by
  apply Rim.three_check G planar.1 (by decide) connected rings
  decide +kernel

noncomputable def augmented : Figure429.rectangle.horizontal.augmented.Iso G where
  vertex := identification.vertex
  edge := tileOrder.optionCongr
  map_ends a := by cases a <;> rfl

end Xu.Figure432
