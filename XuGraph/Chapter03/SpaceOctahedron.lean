import XuGraph.Chapter03.SpatialCheck

namespace Xu.Grid
open Space.Golden
set_option maxHeartbeats 24000000
set_option maxRecDepth 36000

def polyOctahedronX (i : Fin 6) : Space.Golden.Point :=
  ([((-2, 0), (0, 0), (0, 0)),
    ((2, 0), (0, 0), (0, 0)),
    ((0, 0), (-2, 0), (0, 0)),
    ((0, 0), (2, 0), (0, 0)),
    ((0, 0), (0, 0), (-2, 0)),
    ((0, 0), (0, 0), (2, 0))] : List Space.Golden.Point).get i

def polyOctahedronU (i : Fin 12) : Space.Golden.Point :=
  ([((-1, 0), (-1, 0), (0, 0)),
    ((-1, 0), (1, 0), (0, 0)),
    ((-1, 0), (0, 0), (-1, 0)),
    ((-1, 0), (0, 0), (1, 0)),
    ((1, 0), (-1, 0), (0, 0)),
    ((1, 0), (1, 0), (0, 0)),
    ((1, 0), (0, 0), (-1, 0)),
    ((1, 0), (0, 0), (1, 0)),
    ((0, 0), (-1, 0), (-1, 0)),
    ((0, 0), (-1, 0), (1, 0)),
    ((0, 0), (1, 0), (-1, 0)),
    ((0, 0), (1, 0), (1, 0))] : List Space.Golden.Point).get i

def polyOctahedronN (i : Fin 8) : Space.Golden.Point :=
  ([((-1, 0), (-1, 0), (-1, 0)),
    ((-1, 0), (1, 0), (-1, 0)),
    ((-1, 0), (1, 0), (1, 0)),
    ((-1, 0), (-1, 0), (1, 0)),
    ((1, 0), (-1, 0), (1, 0)),
    ((1, 0), (-1, 0), (-1, 0)),
    ((1, 0), (1, 0), (1, 0)),
    ((1, 0), (1, 0), (-1, 0))] : List Space.Golden.Point).get i

theorem polyOctahedronSpaceCheck :
    Space.Golden.test (graph polyOctahedronE) polyOctahedronRims polyOctahedronX polyOctahedronU polyOctahedronN
      (2, 0) (4, 0) (3, 0) := by
  unfold Space.Golden.test
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem polyOctahedronSpace (R : (graph polyOctahedronE).PlaneGraph) :
    ∃ s : Space.Model (graph polyOctahedronE) R.dual,
      s.X = scale (2, 0) ∘ polyOctahedronX ∧ s.U = scale (2, 0) ∘ polyOctahedronU ∧
      ∃ t : Fin 8 ≃ R.Face, (∀ u e, e ∈ R.boundary (t u) ↔ e ∈ (polyOctahedronRims u).edges) ∧
        ∀ u, s.N (t u) = scale (2, 0) (polyOctahedronN u) :=
  realize _ _ _ _ _ _ _ _ R (polyOctahedronFaces R polyOctahedronConnected) polyOctahedronSpaceCheck

end Xu.Grid
