import XuGraph.Chapter03.SpatialCheck

namespace Xu.Grid
open Space.Golden
set_option maxHeartbeats 24000000
set_option maxRecDepth 36000

def polyCubeX (i : Fin 8) : Space.Golden.Point :=
  ([((-1, 0), (-1, 0), (-1, 0)),
    ((-1, 0), (-1, 0), (1, 0)),
    ((-1, 0), (1, 0), (-1, 0)),
    ((-1, 0), (1, 0), (1, 0)),
    ((1, 0), (-1, 0), (-1, 0)),
    ((1, 0), (-1, 0), (1, 0)),
    ((1, 0), (1, 0), (-1, 0)),
    ((1, 0), (1, 0), (1, 0))] : List Space.Golden.Point).get i

def polyCubeU (i : Fin 12) : Space.Golden.Point :=
  ([((-1, 0), (-1, 0), (0, 0)),
    ((-1, 0), (0, 0), (-1, 0)),
    ((0, 0), (-1, 0), (-1, 0)),
    ((-1, 0), (0, 0), (1, 0)),
    ((0, 0), (-1, 0), (1, 0)),
    ((-1, 0), (1, 0), (0, 0)),
    ((0, 0), (1, 0), (-1, 0)),
    ((0, 0), (1, 0), (1, 0)),
    ((1, 0), (-1, 0), (0, 0)),
    ((1, 0), (0, 0), (-1, 0)),
    ((1, 0), (0, 0), (1, 0)),
    ((1, 0), (1, 0), (0, 0))] : List Space.Golden.Point).get i

def polyCubeN (i : Fin 6) : Space.Golden.Point :=
  ([((-2, 0), (0, 0), (0, 0)),
    ((0, 0), (0, 0), (-2, 0)),
    ((0, 0), (-2, 0), (0, 0)),
    ((0, 0), (0, 0), (2, 0)),
    ((0, 0), (2, 0), (0, 0)),
    ((2, 0), (0, 0), (0, 0))] : List Space.Golden.Point).get i

theorem polyCubeSpaceCheck :
    Space.Golden.test (graph polyCubeE) polyCubeRims polyCubeX polyCubeU polyCubeN
      (2, 0) (3, 0) (4, 0) := by
  unfold Space.Golden.test
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem polyCubeSpace (R : (graph polyCubeE).PlaneGraph) :
    ∃ s : Space.Model (graph polyCubeE) R.dual,
      s.X = scale (2, 0) ∘ polyCubeX ∧ s.U = scale (2, 0) ∘ polyCubeU ∧
      ∃ t : Fin 6 ≃ R.Face, (∀ u e, e ∈ R.boundary (t u) ↔ e ∈ (polyCubeRims u).edges) ∧
        ∀ u, s.N (t u) = scale (2, 0) (polyCubeN u) :=
  realize _ _ _ _ _ _ _ _ R (polyCubeFaces R polyCubeConnected) polyCubeSpaceCheck

end Xu.Grid
