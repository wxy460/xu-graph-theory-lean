import XuGraph.Chapter03.GridDrawing

namespace Xu.Grid
set_option maxHeartbeats 18000000
set_option maxRecDepth 32000

def augmentedE (i : Fin 22) : Fin 15 × Fin 15 :=
  ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 0), (9, 1), (9, 8), (9, 10), (10, 11), (11, 12), (12, 13), (13, 14), (14, 10), (2, 11), (3, 12), (5, 13), (7, 14), (4, 6)] : List (Fin 15 × Fin 15)).get i
def augmentedP (i : Fin 15) : Point :=
  ([(0, 399), (236, 322), (381, 123), (379, -124), (234, -324), (13, -242), (-235, -323), (-381, 123), (-235, 325), (14, 259), (44, 128), (212, 70), (210, -44), (42, -74), (-99, 60)] : List Point).get i

theorem augmentedOK : test augmentedE augmentedP := by decide +kernel

theorem augmentedPlanar : (graph augmentedE).Simple ∧ (graph augmentedE).StraightPlanar :=
  ⟨simple augmentedOK,straight augmentedOK⟩

end Xu.Grid
