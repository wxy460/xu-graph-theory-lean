import XuGraph.Chapter03.GridDrawing
import XuGraph.Chapter03.PlatoTypes
import XuGraph.Chapter03.RimCheck

namespace Xu.Grid
set_option maxHeartbeats 18000000
set_option maxRecDepth 32000

def polyOctahedronE (i : Fin 12) : Fin 6 × Fin 6 :=
  ([(0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5)] : List (Fin 6 × Fin 6)).get i
def polyOctahedronP (i : Fin 6) : Point :=
  ([(-70, 39), (347, -201), (0, -80), (-1, 400), (-348, -200), (68, 39)] : List Point).get i

theorem polyOctahedronOK : test polyOctahedronE polyOctahedronP := by decide +kernel

theorem polyOctahedronPlanar : (graph polyOctahedronE).Simple ∧ (graph polyOctahedronE).StraightPlanar :=
  ⟨simple polyOctahedronOK,straight polyOctahedronOK⟩


def polyOctahedronTour : List (Fin 12 × Fin 6) :=
  [(0,2),(4,1),(5,3),(11,5),(11,3),(10,4),(10,3),(5,1),(4,2),(0,0)]

theorem polyOctahedronConnected : (graph polyOctahedronE).Connected :=
  Rim.connected_check _ 0 polyOctahedronTour (by decide +kernel) (by decide +kernel)

def polyOctahedronNeighbors (v : Fin 6) : Fin 6 × List (Fin 12 × Fin 6) :=
  ([(3,[(10,4),(8,2),(9,5),(11,3)]),
    (5,[(9,2),(8,4),(10,3),(11,5)]),
    (5,[(3,0),(2,4),(6,1),(7,5)]),
    (5,[(3,0),(2,4),(6,1),(7,5)]),
    (2,[(0,0),(1,3),(5,1),(4,2)]),
    (2,[(0,0),(1,3),(5,1),(4,2)])] : List (Fin 6 × List (Fin 12 × Fin 6))).get v

theorem polyOctahedronThree : (graph polyOctahedronE).ThreeConnected := by
  apply Rim.three_check _ polyOctahedronPlanar.1 (by decide) polyOctahedronConnected polyOctahedronNeighbors
  decide +kernel

theorem polyOctahedronRegular : (graph polyOctahedronE).Regular 4 := by
  unfold UGraph.Regular
  decide +kernel

def polyOctahedronRims (i : Fin 8) : Rim (Fin 6) (Fin 12) :=
  ([⟨0,[(2,4),(8,2),(0,0)],1,[(9,11,5),(3,11,5),(7,5,1),(6,5,1),(4,5,1),(11,1,3),(10,1,3),(5,1,3)]⟩,
   ⟨0,[(1,3),(10,4),(2,0)],0,[(11,9,5),(3,9,5),(7,4,1),(6,4,1),(5,4,1),(9,0,2),(8,0,2),(4,0,2)]⟩,
   ⟨0,[(3,5),(11,3),(1,0)],0,[(10,8,4),(2,8,4),(7,4,1),(6,4,1),(5,4,1),(9,0,2),(8,0,2),(4,0,2)]⟩,
   ⟨0,[(0,2),(9,5),(3,0)],1,[(8,10,4),(2,10,4),(7,5,1),(6,5,1),(4,5,1),(11,1,3),(10,1,3),(5,1,3)]⟩,
   ⟨2,[(4,1),(7,5),(9,2)],0,[(8,2,4),(6,2,4),(11,1,3),(10,1,3),(5,1,3),(3,0,0),(2,0,0),(1,0,0)]⟩,
   ⟨2,[(8,4),(6,1),(4,2)],0,[(9,3,5),(7,3,5),(11,1,3),(10,1,3),(5,1,3),(3,0,0),(2,0,0),(1,0,0)]⟩,
   ⟨3,[(11,5),(7,1),(5,3)],0,[(10,2,4),(6,2,4),(9,0,2),(8,0,2),(4,0,2),(3,0,0),(2,0,0),(1,0,0)]⟩,
   ⟨3,[(5,1),(6,4),(10,3)],0,[(11,3,5),(7,3,5),(9,0,2),(8,0,2),(4,0,2),(3,0,0),(2,0,0),(1,0,0)]⟩] : List (Rim (Fin 6) (Fin 12))).get i

theorem polyOctahedronRims_valid : ∀ i, Rim.valid (graph polyOctahedronE) (polyOctahedronRims i) := by
  decide +kernel

theorem polyOctahedronRims_distinct : ∀ i j, (polyOctahedronRims i).edges = (polyOctahedronRims j).edges → i = j := by
  decide +kernel

theorem polyOctahedronFaces (R : (graph polyOctahedronE).PlaneGraph) (c : (graph polyOctahedronE).Connected) :
    ∃ g : Fin 8 ≃ R.Face, (∀ i e, e ∈ R.boundary (g i) ↔ e ∈ (polyOctahedronRims i).edges) ∧
      ∀ i, R.faceDegree (g i) = (polyOctahedronRims i).route.length := by
  apply R.face_table polyOctahedronRims polyOctahedronRims_valid polyOctahedronRims_distinct
  have h := R.euler c
  rw [UGraph.order,UGraph.size,Fintype.card_fin,Fintype.card_fin] at h
  rw [Fintype.card_fin]
  omega

theorem polyOctahedronPlato (R : (graph polyOctahedronE).PlaneGraph) : R.Plato 3 4 := by
  refine ⟨⟨polyOctahedronPlanar.1,polyOctahedronThree⟩,polyOctahedronRegular,?_⟩
  obtain ⟨g,_,d⟩ := polyOctahedronFaces R polyOctahedronConnected
  have l : ∀ i, (polyOctahedronRims i).route.length = 3 := by decide +kernel
  intro U
  obtain ⟨i,rfl⟩ := g.surjective U
  exact (d i).trans (l i)

theorem polyOctahedronRealized :
    (drawing polyOctahedronOK).Plato 3 4 ∧ Solid.octahedron.signature =
      (3,4,(graph polyOctahedronE).order,(graph polyOctahedronE).size,(drawing polyOctahedronOK).faceCount) := by
  have t := (drawing polyOctahedronOK).euler polyOctahedronConnected
  change 6 + (drawing polyOctahedronOK).faceCount = 12 + 2 at t
  have z : (drawing polyOctahedronOK).faceCount = 8 := by omega
  exact ⟨polyOctahedronPlato _,by rw [z];rfl⟩

end Xu.Grid
