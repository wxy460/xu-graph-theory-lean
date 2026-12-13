import XuGraph.Chapter03.GridDrawing
import XuGraph.Chapter03.PlatoTypes
import XuGraph.Chapter03.RimCheck

namespace Xu.Grid
set_option maxHeartbeats 18000000
set_option maxRecDepth 32000

def polyTetrahedronE (i : Fin 6) : Fin 4 × Fin 4 :=
  ([(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] : List (Fin 4 × Fin 4)).get i
def polyTetrahedronP (i : Fin 4) : Point :=
  ([(0, -1), (0, 399), (347, -200), (-348, -200)] : List Point).get i

theorem polyTetrahedronOK : test polyTetrahedronE polyTetrahedronP := by decide +kernel

theorem polyTetrahedronPlanar : (graph polyTetrahedronE).Simple ∧ (graph polyTetrahedronE).StraightPlanar :=
  ⟨simple polyTetrahedronOK,straight polyTetrahedronOK⟩


def polyTetrahedronTour : List (Fin 6 × Fin 4) :=
  [(0,1),(3,2),(5,3),(5,2),(3,1),(0,0)]

theorem polyTetrahedronConnected : (graph polyTetrahedronE).Connected :=
  Rim.connected_check _ 0 polyTetrahedronTour (by decide +kernel) (by decide +kernel)

def polyTetrahedronNeighbors (v : Fin 4) : Fin 4 × List (Fin 6 × Fin 4) :=
  ([(2,[(3,1),(4,3),(5,2)]),
    (0,[(1,2),(5,3),(2,0)]),
    (0,[(0,1),(4,3),(2,0)]),
    (0,[(1,2),(3,1),(0,0)])] : List (Fin 4 × List (Fin 6 × Fin 4))).get v

theorem polyTetrahedronThree : (graph polyTetrahedronE).ThreeConnected := by
  apply Rim.three_check _ polyTetrahedronPlanar.1 (by decide) polyTetrahedronConnected polyTetrahedronNeighbors
  decide +kernel

theorem polyTetrahedronRegular : (graph polyTetrahedronE).Regular 3 := by
  unfold UGraph.Regular
  decide +kernel

def polyTetrahedronRims (i : Fin 4) : Rim (Fin 4) (Fin 6) :=
  ([⟨0,[(1,2),(3,1),(0,0)],2,[(5,2,3),(4,2,3)]⟩,
   ⟨0,[(2,3),(5,2),(1,0)],0,[(4,0,1),(3,0,1)]⟩,
   ⟨0,[(0,1),(4,3),(2,0)],1,[(5,1,2),(3,1,2)]⟩,
   ⟨1,[(3,2),(5,3),(4,1)],0,[(2,0,0),(1,0,0)]⟩] : List (Rim (Fin 4) (Fin 6))).get i

theorem polyTetrahedronRims_valid : ∀ i, Rim.valid (graph polyTetrahedronE) (polyTetrahedronRims i) := by
  decide +kernel

theorem polyTetrahedronRims_distinct : ∀ i j, (polyTetrahedronRims i).edges = (polyTetrahedronRims j).edges → i = j := by
  decide +kernel

theorem polyTetrahedronFaces (R : (graph polyTetrahedronE).PlaneGraph) (c : (graph polyTetrahedronE).Connected) :
    ∃ g : Fin 4 ≃ R.Face, (∀ i e, e ∈ R.boundary (g i) ↔ e ∈ (polyTetrahedronRims i).edges) ∧
      ∀ i, R.faceDegree (g i) = (polyTetrahedronRims i).route.length := by
  apply R.face_table polyTetrahedronRims polyTetrahedronRims_valid polyTetrahedronRims_distinct
  have h := R.euler c
  rw [UGraph.order,UGraph.size,Fintype.card_fin,Fintype.card_fin] at h
  rw [Fintype.card_fin]
  omega

theorem polyTetrahedronPlato (R : (graph polyTetrahedronE).PlaneGraph) : R.Plato 3 3 := by
  refine ⟨⟨polyTetrahedronPlanar.1,polyTetrahedronThree⟩,polyTetrahedronRegular,?_⟩
  obtain ⟨g,_,d⟩ := polyTetrahedronFaces R polyTetrahedronConnected
  have l : ∀ i, (polyTetrahedronRims i).route.length = 3 := by decide +kernel
  intro U
  obtain ⟨i,rfl⟩ := g.surjective U
  exact (d i).trans (l i)

theorem polyTetrahedronRealized :
    (drawing polyTetrahedronOK).Plato 3 3 ∧ Solid.tetrahedron.signature =
      (3,3,(graph polyTetrahedronE).order,(graph polyTetrahedronE).size,(drawing polyTetrahedronOK).faceCount) := by
  have t := (drawing polyTetrahedronOK).euler polyTetrahedronConnected
  change 4 + (drawing polyTetrahedronOK).faceCount = 6 + 2 at t
  have z : (drawing polyTetrahedronOK).faceCount = 4 := by omega
  exact ⟨polyTetrahedronPlato _,by rw [z];rfl⟩

end Xu.Grid
