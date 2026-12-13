import XuGraph.Chapter03.SpatialCheck

namespace Xu.Grid
open Space.Golden
set_option maxHeartbeats 24000000
set_option maxRecDepth 36000

def polyIcosahedronX (i : Fin 12) : Space.Golden.Point :=
  ([((0, 0), (-2, 0), (0, -2)),
    ((0, 0), (-2, 0), (0, 2)),
    ((0, 0), (2, 0), (0, -2)),
    ((0, 0), (2, 0), (0, 2)),
    ((-2, 0), (0, -2), (0, 0)),
    ((-2, 0), (0, 2), (0, 0)),
    ((2, 0), (0, -2), (0, 0)),
    ((2, 0), (0, 2), (0, 0)),
    ((0, -2), (0, 0), (-2, 0)),
    ((0, 2), (0, 0), (-2, 0)),
    ((0, -2), (0, 0), (2, 0)),
    ((0, 2), (0, 0), (2, 0))] : List Space.Golden.Point).get i

def polyIcosahedronU (i : Fin 30) : Space.Golden.Point :=
  ([((0, 0), (0, 0), (0, -2)),
    ((-1, 0), (-1, -1), (0, -1)),
    ((1, 0), (-1, -1), (0, -1)),
    ((0, -1), (-1, 0), (-1, -1)),
    ((0, 1), (-1, 0), (-1, -1)),
    ((0, 0), (0, 0), (0, 2)),
    ((-1, 0), (-1, -1), (0, 1)),
    ((1, 0), (-1, -1), (0, 1)),
    ((0, -1), (-1, 0), (1, 1)),
    ((0, 1), (-1, 0), (1, 1)),
    ((-1, 0), (1, 1), (0, -1)),
    ((1, 0), (1, 1), (0, -1)),
    ((0, -1), (1, 0), (-1, -1)),
    ((0, 1), (1, 0), (-1, -1)),
    ((-1, 0), (1, 1), (0, 1)),
    ((1, 0), (1, 1), (0, 1)),
    ((0, -1), (1, 0), (1, 1)),
    ((0, 1), (1, 0), (1, 1)),
    ((0, 0), (0, -2), (0, 0)),
    ((-1, -1), (0, -1), (-1, 0)),
    ((-1, -1), (0, -1), (1, 0)),
    ((0, 0), (0, 2), (0, 0)),
    ((-1, -1), (0, 1), (-1, 0)),
    ((-1, -1), (0, 1), (1, 0)),
    ((1, 1), (0, -1), (-1, 0)),
    ((1, 1), (0, -1), (1, 0)),
    ((1, 1), (0, 1), (-1, 0)),
    ((1, 1), (0, 1), (1, 0)),
    ((0, -2), (0, 0), (0, 0)),
    ((0, 2), (0, 0), (0, 0))] : List Space.Golden.Point).get i

def polyIcosahedronN (i : Fin 20) : Space.Golden.Point :=
  ([((-2, 2), (0, 0), (0, -2)),
    ((2, 0), (-2, 0), (-2, 0)),
    ((0, 0), (0, -2), (2, -2)),
    ((-2, 0), (-2, 0), (-2, 0)),
    ((2, -2), (0, 0), (0, -2)),
    ((-2, 0), (2, 0), (-2, 0)),
    ((0, 0), (0, 2), (2, -2)),
    ((2, 0), (2, 0), (-2, 0)),
    ((0, 0), (0, -2), (-2, 2)),
    ((-2, 0), (-2, 0), (2, 0)),
    ((0, -2), (2, -2), (0, 0)),
    ((0, 2), (2, -2), (0, 0)),
    ((2, 0), (-2, 0), (2, 0)),
    ((0, -2), (-2, 2), (0, 0)),
    ((0, 2), (-2, 2), (0, 0)),
    ((-2, 2), (0, 0), (0, 2)),
    ((2, -2), (0, 0), (0, 2)),
    ((-2, 0), (2, 0), (2, 0)),
    ((0, 0), (0, 2), (-2, 2)),
    ((2, 0), (2, 0), (2, 0))] : List Space.Golden.Point).get i

theorem polyIcosahedronSpaceCheck :
    Space.Golden.test (graph polyIcosahedronE) polyIcosahedronRims polyIcosahedronX polyIcosahedronU polyIcosahedronN
      (4, 4) (8, 4) (12, 0) := by
  unfold Space.Golden.test
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem polyIcosahedronSpace (R : (graph polyIcosahedronE).PlaneGraph) :
    ∃ s : Space.Model (graph polyIcosahedronE) R.dual,
      s.X = scale (4, 4) ∘ polyIcosahedronX ∧ s.U = scale (4, 4) ∘ polyIcosahedronU ∧
      ∃ t : Fin 20 ≃ R.Face, (∀ u e, e ∈ R.boundary (t u) ↔ e ∈ (polyIcosahedronRims u).edges) ∧
        ∀ u, s.N (t u) = scale (4, 4) (polyIcosahedronN u) :=
  realize _ _ _ _ _ _ _ _ R (polyIcosahedronFaces R polyIcosahedronConnected) polyIcosahedronSpaceCheck

end Xu.Grid
