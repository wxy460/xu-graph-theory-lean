import XuGraph.Chapter03.GridDrawing

namespace Xu.Grid
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

def octahedronE (i : Fin 12) : Fin 6 × Fin 6 :=
  ([(0,2), (0,3), (0,4), (0,5), (1,2), (1,3), (1,4), (1,5), (2,4), (2,5), (3,4), (3,5)] : List (Fin 6 × Fin 6)).get i
def octahedronP (i : Fin 6) : Point :=
  ([(-61,-35), (12,7), (61,-35), (-12,7), (0,70), (0,-14)] : List (Point)).get i

theorem octahedronOK : test octahedronE octahedronP := by decide +kernel

theorem octahedronPlanar : (graph octahedronE).Simple ∧ (graph octahedronE).StraightPlanar :=
  ⟨simple octahedronOK,straight octahedronOK⟩

def primalE (i : Fin 14) : Fin 8 × Fin 8 :=
  ([(0,1), (0,2), (0,5), (0,7), (1,3), (1,5), (2,4), (2,7), (3,6), (3,7), (4,5), (4,6), (5,6), (6,7)] : List (Fin 8 × Fin 8)).get i
def primalP (i : Fin 8) : Point :=
  ([(0,-70), (-27,-27), (70,0), (-12,-12), (0,70), (-70,0), (-18,10), (10,-18)] : List (Point)).get i

theorem primalOK : test primalE primalP := by decide +kernel

theorem primalPlanar : (graph primalE).Simple ∧ (graph primalE).StraightPlanar :=
  ⟨simple primalOK,straight primalOK⟩

def otherLayerE (i : Fin 14) : Fin 8 × Fin 8 :=
  ([(0,3), (0,4), (0,6), (1,2), (1,4), (1,6), (1,7), (2,3), (2,5), (2,6), (3,4), (3,5), (4,7), (5,7)] : List (Fin 8 × Fin 8)).get i
def otherLayerP (i : Fin 8) : Point :=
  ([(0,-70), (0,70), (10,18), (-18,-10), (-70,0), (-12,12), (70,0), (-27,27)] : List (Point)).get i

theorem otherLayerOK : test otherLayerE otherLayerP := by decide +kernel

theorem otherLayerPlanar : (graph otherLayerE).Simple ∧ (graph otherLayerE).StraightPlanar :=
  ⟨simple otherLayerOK,straight otherLayerOK⟩

def fanE (i : Fin 17) : Fin 10 × Fin 10 :=
  ([(0,8), (0,9), (1,8), (1,9), (2,8), (2,9), (3,8), (3,9), (4,8), (4,9), (5,8), (5,9), (6,8), (6,9), (7,8), (7,9), (8,9)] : List (Fin 10 × Fin 10)).get i
def fanP (i : Fin 10) : Point :=
  ([(0,20), (2,41), (-1,63), (1,86), (-2,110), (3,136), (1,164), (4,196), (-80,0), (80,0)] : List (Point)).get i

theorem fanOK : test fanE fanP := by decide +kernel

theorem fanPlanar : (graph fanE).Simple ∧ (graph fanE).StraightPlanar :=
  ⟨simple fanOK,straight fanOK⟩

end Xu.Grid
