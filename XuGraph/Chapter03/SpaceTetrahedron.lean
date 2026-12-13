import XuGraph.Chapter03.SpatialCheck

namespace Xu.Grid
open Space.Golden
set_option maxHeartbeats 24000000
set_option maxRecDepth 36000

def polyTetrahedronX (i : Fin 4) : Space.Golden.Point :=
  ([((-1, 0), (-1, 0), (1, 0)),
    ((-1, 0), (1, 0), (-1, 0)),
    ((1, 0), (-1, 0), (-1, 0)),
    ((1, 0), (1, 0), (1, 0))] : List Space.Golden.Point).get i

def polyTetrahedronU (i : Fin 6) : Space.Golden.Point :=
  ([((-1, 0), (0, 0), (0, 0)),
    ((0, 0), (-1, 0), (0, 0)),
    ((0, 0), (0, 0), (1, 0)),
    ((0, 0), (0, 0), (-1, 0)),
    ((0, 0), (1, 0), (0, 0)),
    ((1, 0), (0, 0), (0, 0))] : List Space.Golden.Point).get i

def polyTetrahedronN (i : Fin 4) : Space.Golden.Point :=
  ([((-1, 0), (-1, 0), (-1, 0)),
    ((1, 0), (-1, 0), (1, 0)),
    ((-1, 0), (1, 0), (1, 0)),
    ((1, 0), (1, 0), (-1, 0))] : List Space.Golden.Point).get i

theorem polyTetrahedronSpaceCheck :
    Space.Golden.test (graph polyTetrahedronE) polyTetrahedronRims polyTetrahedronX polyTetrahedronU polyTetrahedronN
      (1, 0) (3, 0) (3, 0) := by
  unfold Space.Golden.test
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem polyTetrahedronSpace (R : (graph polyTetrahedronE).PlaneGraph) :
    ∃ s : Space.Model (graph polyTetrahedronE) R.dual,
      s.X = scale (1, 0) ∘ polyTetrahedronX ∧ s.U = scale (1, 0) ∘ polyTetrahedronU ∧
      ∃ t : Fin 4 ≃ R.Face, (∀ u e, e ∈ R.boundary (t u) ↔ e ∈ (polyTetrahedronRims u).edges) ∧
        ∀ u, s.N (t u) = scale (1, 0) (polyTetrahedronN u) :=
  realize _ _ _ _ _ _ _ _ R (polyTetrahedronFaces R polyTetrahedronConnected) polyTetrahedronSpaceCheck

end Xu.Grid
