import XuGraph.Chapter03.SpatialCheck

namespace Xu.Grid
open Space.Golden
set_option maxHeartbeats 24000000
set_option maxRecDepth 36000

def polyDodecahedronX (i : Fin 20) : Space.Golden.Point :=
  ([((-2, 0), (-2, 0), (-2, 0)),
    ((-2, 0), (-2, 0), (2, 0)),
    ((-2, 0), (2, 0), (-2, 0)),
    ((-2, 0), (2, 0), (2, 0)),
    ((2, 0), (-2, 0), (-2, 0)),
    ((2, 0), (-2, 0), (2, 0)),
    ((2, 0), (2, 0), (-2, 0)),
    ((2, 0), (2, 0), (2, 0)),
    ((0, 0), (2, -2), (0, -2)),
    ((0, 0), (2, -2), (0, 2)),
    ((0, 0), (-2, 2), (0, -2)),
    ((0, 0), (-2, 2), (0, 2)),
    ((2, -2), (0, -2), (0, 0)),
    ((2, -2), (0, 2), (0, 0)),
    ((-2, 2), (0, -2), (0, 0)),
    ((-2, 2), (0, 2), (0, 0)),
    ((0, -2), (0, 0), (2, -2)),
    ((0, 2), (0, 0), (2, -2)),
    ((0, -2), (0, 0), (-2, 2)),
    ((0, 2), (0, 0), (-2, 2))] : List Space.Golden.Point).get i

def polyDodecahedronU (i : Fin 30) : Space.Golden.Point :=
  ([((-1, 0), (0, -1), (-1, -1)),
    ((0, -1), (-1, -1), (-1, 0)),
    ((-1, -1), (-1, 0), (0, -1)),
    ((-1, 0), (0, -1), (1, 1)),
    ((0, -1), (-1, -1), (1, 0)),
    ((-1, -1), (-1, 0), (0, 1)),
    ((-1, 0), (0, 1), (-1, -1)),
    ((0, -1), (1, 1), (-1, 0)),
    ((-1, -1), (1, 0), (0, -1)),
    ((-1, 0), (0, 1), (1, 1)),
    ((0, -1), (1, 1), (1, 0)),
    ((-1, -1), (1, 0), (0, 1)),
    ((1, 0), (0, -1), (-1, -1)),
    ((0, 1), (-1, -1), (-1, 0)),
    ((1, 1), (-1, 0), (0, -1)),
    ((1, 0), (0, -1), (1, 1)),
    ((0, 1), (-1, -1), (1, 0)),
    ((1, 1), (-1, 0), (0, 1)),
    ((1, 0), (0, 1), (-1, -1)),
    ((0, 1), (1, 1), (-1, 0)),
    ((1, 1), (1, 0), (0, -1)),
    ((1, 0), (0, 1), (1, 1)),
    ((0, 1), (1, 1), (1, 0)),
    ((1, 1), (1, 0), (0, 1)),
    ((0, 0), (0, 0), (0, -2)),
    ((0, 0), (0, 0), (0, 2)),
    ((0, 0), (0, -2), (0, 0)),
    ((0, 0), (0, 2), (0, 0)),
    ((0, -2), (0, 0), (0, 0)),
    ((0, 2), (0, 0), (0, 0))] : List Space.Golden.Point).get i

def polyDodecahedronN (i : Fin 12) : Space.Golden.Point :=
  ([((0, 0), (0, -2), (-2, 0)),
    ((0, -2), (-2, 0), (0, 0)),
    ((-2, 0), (0, 0), (0, -2)),
    ((2, 0), (0, 0), (0, -2)),
    ((0, 0), (0, -2), (2, 0)),
    ((0, -2), (2, 0), (0, 0)),
    ((-2, 0), (0, 0), (0, 2)),
    ((2, 0), (0, 0), (0, 2)),
    ((0, 0), (0, 2), (-2, 0)),
    ((0, 0), (0, 2), (2, 0)),
    ((0, 2), (-2, 0), (0, 0)),
    ((0, 2), (2, 0), (0, 0))] : List Space.Golden.Point).get i

theorem polyDodecahedronSpaceCheck :
    Space.Golden.test (graph polyDodecahedronE) polyDodecahedronRims polyDodecahedronX polyDodecahedronU polyDodecahedronN
      (4, 4) (12, 0) (8, 4) := by
  unfold Space.Golden.test
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem polyDodecahedronSpace (R : (graph polyDodecahedronE).PlaneGraph) :
    ∃ s : Space.Model (graph polyDodecahedronE) R.dual,
      s.X = scale (4, 4) ∘ polyDodecahedronX ∧ s.U = scale (4, 4) ∘ polyDodecahedronU ∧
      ∃ t : Fin 12 ≃ R.Face, (∀ u e, e ∈ R.boundary (t u) ↔ e ∈ (polyDodecahedronRims u).edges) ∧
        ∀ u, s.N (t u) = scale (4, 4) (polyDodecahedronN u) :=
  realize _ _ _ _ _ _ _ _ R (polyDodecahedronFaces R polyDodecahedronConnected) polyDodecahedronSpaceCheck

end Xu.Grid
