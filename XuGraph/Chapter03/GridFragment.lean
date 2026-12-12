import XuGraph.Chapter03.GridDrawing

namespace Xu.Grid
set_option maxHeartbeats 18000000
set_option maxRecDepth 32000

def fragmentE (i : Fin 21) : Fin 15 × Fin 15 :=
  ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 0), (9, 1), (9, 8), (9, 10), (10, 11), (11, 12), (12, 13), (13, 14), (14, 10), (2, 11), (3, 12), (5, 13), (7, 14)] : List (Fin 15 × Fin 15)).get i
def fragmentP (i : Fin 15) : Point :=
  ([(0, 399), (258, 305), (394, 69), (345, -200), (136, -376), (-138, -377), (-347, -199), (-395, 69), (-257, 308), (8, 230), (24, 76), (196, 9), (168, -120), (-35, -167), (-136, -7)] : List Point).get i

theorem fragmentOK : test fragmentE fragmentP := by decide +kernel

theorem fragmentPlanar : (graph fragmentE).Simple ∧ (graph fragmentE).StraightPlanar :=
  ⟨simple fragmentOK,straight fragmentOK⟩

end Xu.Grid
