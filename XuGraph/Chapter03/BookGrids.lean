import XuGraph.Chapter03.GridDrawing

namespace Xu.Grid
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

def isolateE (i : Fin 3) : Fin 4 × Fin 4 :=
  ([(0,1), (1,2), (2,0)] : List (Fin 4 × Fin 4)).get i
def isolateP (i : Fin 4) : Point :=
  ([(0,0), (4,0), (2,4), (6,2)] : List (Point)).get i

theorem isolateOK : test isolateE isolateP := by decide +kernel

theorem isolatePlanar : (graph isolateE).Simple ∧ (graph isolateE).StraightPlanar :=
  ⟨simple isolateOK,straight isolateOK⟩

def fig32E (i : Fin 8) : Fin 6 × Fin 6 :=
  ([(0,3), (0,4), (0,5), (1,3), (1,4), (1,5), (2,4), (2,5)] : List (Fin 6 × Fin 6)).get i
def fig32P (i : Fin 6) : Point :=
  ([(1,11), (-10,-1), (5,1), (-6,6), (0,4), (11,0)] : List (Point)).get i
def fig32Source (i : Fin 6) : Point :=
  ([(0,10), (6,10), (12,10), (0,0), (6,0), (12,0)] : List (Point)).get i

theorem fig32OK : test fig32E fig32P := by decide +kernel

theorem fig32Planar : (graph fig32E).Simple ∧ (graph fig32E).StraightPlanar :=
  ⟨simple fig32OK,straight fig32OK⟩

def fig34E (i : Fin 9) : Fin 5 × Fin 5 :=
  ([(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,4), (2,3), (3,4)] : List (Fin 5 × Fin 5)).get i
def fig34P (i : Fin 5) : Point :=
  ([(-10,0), (10,0), (0,14), (0,7), (1,3)] : List (Point)).get i
def fig34Source (i : Fin 5) : Point :=
  ([(-9,3), (9,3), (0,9), (-6,-7), (6,-7)] : List (Point)).get i

theorem fig34OK : test fig34E fig34P := by decide +kernel

theorem fig34Planar : (graph fig34E).Simple ∧ (graph fig34E).StraightPlanar :=
  ⟨simple fig34OK,straight fig34OK⟩

def fig35E (i : Fin 30) : Fin 12 × Fin 12 :=
  ([(0,1), (1,2), (2,3), (3,4), (4,5), (5,6), (6,7), (7,8), (8,9), (9,10), (10,11), (11,0), (0,5), (0,7), (0,8), (1,4), (1,5), (1,11), (2,4), (2,10), (2,11), (3,6), (3,9), (3,10), (4,6), (5,7), (6,9), (7,9), (8,10), (8,11)] : List (Fin 12 × Fin 12)).get i
def fig35P (i : Fin 12) : Point :=
  ([(0,27), (49,-55), (47,-27), (52,-1), (66,-13), (96,28), (69,9), (48,18), (27,9), (46,6), (43,-9), (33,-10)] : List (Point)).get i
def fig35Source (i : Fin 12) : Point :=
  ([(0,-100), (50,-87), (87,-50), (100,0), (87,50), (50,87), (0,100), (-50,87), (-87,50), (-100,0), (-87,-50), (-50,-87)] : List (Point)).get i

theorem fig35OK : test fig35E fig35P := by decide +kernel

theorem fig35Planar : (graph fig35E).Simple ∧ (graph fig35E).StraightPlanar :=
  ⟨simple fig35OK,straight fig35OK⟩

def leftE (i : Fin 15) : Fin 8 × Fin 8 :=
  ([(0,1), (2,3), (3,4), (4,5), (5,6), (6,7), (7,0), (0,3), (0,4), (1,7), (1,6), (1,5), (7,2), (6,2), (5,2)] : List (Fin 8 × Fin 8)).get i
def leftP (i : Fin 8) : Point :=
  ([(-70,0), (0,70), (16,8), (-18,-21), (0,-70), (70,0), (19,26), (-9,26)] : List (Point)).get i
def leftSource (i : Fin 8) : Point :=
  ([(0,24), (16,29), (36,29), (52,24), (52,5), (36,0), (16,0), (0,5)] : List (Point)).get i

theorem leftOK : test leftE leftP := by decide +kernel

theorem leftPlanar : (graph leftE).Simple ∧ (graph leftE).StraightPlanar :=
  ⟨simple leftOK,straight leftOK⟩

def rightE (i : Fin 21) : Fin 9 × Fin 9 :=
  ([(0,1), (1,2), (2,3), (3,4), (4,5), (5,6), (6,0), (0,2), (0,4), (0,5), (1,6), (1,7), (2,7), (2,8), (2,4), (3,8), (4,8), (5,8), (5,7), (6,7), (7,8)] : List (Fin 9 × Fin 9)).get i
def rightP (i : Fin 9) : Point :=
  ([(-12,11), (1,9), (0,-9), (0,-26), (-60,-35), (-1,69), (-1,26), (11,11), (60,-36)] : List (Point)).get i
def rightSource (i : Fin 9) : Point :=
  ([(0,12), (14,29), (35,29), (46,21), (46,12), (33,1), (18,0), (22,16), (33,17)] : List (Point)).get i

theorem rightOK : test rightE rightP := by decide +kernel

theorem rightPlanar : (graph rightE).Simple ∧ (graph rightE).StraightPlanar :=
  ⟨simple rightOK,straight rightOK⟩

def herschelE (i : Fin 18) : Fin 11 × Fin 11 :=
  ([(0,5), (1,5), (3,5), (0,6), (1,6), (4,6), (0,7), (2,7), (3,7), (0,8), (2,8), (4,8), (1,9), (2,9), (3,9), (1,10), (2,10), (4,10)] : List (Fin 11 × Fin 11)).get i
def herschelP (i : Fin 11) : Point :=
  ([(41,0), (39,21), (40,-22), (19,1), (59,0), (31,8), (50,6), (30,-8), (50,-8), (1,1), (80,-1)] : List (Point)).get i

theorem herschelOK : test herschelE herschelP := by decide +kernel

theorem herschelPlanar : (graph herschelE).Simple ∧ (graph herschelE).StraightPlanar :=
  ⟨simple herschelOK,straight herschelOK⟩

end Xu.Grid
