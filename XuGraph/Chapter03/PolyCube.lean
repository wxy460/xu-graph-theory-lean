import XuGraph.Chapter03.GridDrawing
import XuGraph.Chapter03.PlatoTypes
import XuGraph.Chapter03.RimCheck

namespace Xu.Grid
set_option maxHeartbeats 18000000
set_option maxRecDepth 32000

def polyCubeE (i : Fin 12) : Fin 8 × Fin 8 :=
  ([(0, 1), (0, 2), (0, 4), (1, 3), (1, 5), (2, 3), (2, 6), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)] : List (Fin 8 × Fin 8)).get i
def polyCubeP (i : Fin 8) : Point :=
  ([(0, 135), (134, 0), (-132, -1), (1, -134), (-1, 399), (399, 1), (-401, 0), (0, -400)] : List Point).get i

theorem polyCubeOK : test polyCubeE polyCubeP := by decide +kernel

theorem polyCubePlanar : (graph polyCubeE).Simple ∧ (graph polyCubeE).StraightPlanar :=
  ⟨simple polyCubeOK,straight polyCubeOK⟩


def polyCubeTour : List (Fin 12 × Fin 8) :=
  [(0,1),(3,3),(5,2),(6,6),(9,4),(8,5),(10,7),(10,5),(8,4),(9,6),(6,2),(5,3),(3,1),(0,0)]

theorem polyCubeConnected : (graph polyCubeE).Connected :=
  Rim.connected_check _ 0 polyCubeTour (by decide +kernel) (by decide +kernel)

def polyCubeNeighbors (v : Fin 8) : Fin 8 × List (Fin 12 × Fin 8) :=
  ([(1,[(3,3),(5,2),(6,6),(9,4),(8,5),(4,1)]),
    (3,[(5,2),(1,0),(2,4),(8,5),(10,7),(7,3)]),
    (6,[(9,4),(2,0),(0,1),(3,3),(7,7),(11,6)]),
    (2,[(1,0),(0,1),(4,5),(10,7),(11,6),(6,2)]),
    (5,[(4,1),(0,0),(1,2),(6,6),(11,7),(10,5)]),
    (7,[(7,3),(3,1),(0,0),(2,4),(9,6),(11,7)]),
    (4,[(2,0),(1,2),(5,3),(7,7),(10,5),(8,4)]),
    (5,[(4,1),(3,3),(5,2),(6,6),(9,4),(8,5)])] : List (Fin 8 × List (Fin 12 × Fin 8))).get v

theorem polyCubeThree : (graph polyCubeE).ThreeConnected := by
  apply Rim.three_check _ polyCubePlanar.1 (by decide) polyCubeConnected polyCubeNeighbors
  decide +kernel

theorem polyCubeRegular : (graph polyCubeE).Regular 3 := by
  unfold UGraph.Regular
  decide +kernel

def polyCubeRims (i : Fin 6) : Rim (Fin 8) (Fin 12) :=
  ([⟨0,[(1,2),(5,3),(3,1),(0,0)],2,[(7,10,7),(11,9,6),(6,9,6),(10,8,5),(4,8,5),(9,2,4),(8,2,4)]⟩,
   ⟨0,[(2,4),(9,6),(6,2),(1,0)],0,[(11,7,7),(10,4,5),(8,4,5),(7,3,3),(5,3,3),(4,0,1),(3,0,1)]⟩,
   ⟨0,[(0,1),(4,5),(8,4),(2,0)],1,[(10,7,7),(11,6,6),(9,6,6),(7,5,3),(3,5,3),(6,1,2),(5,1,2)]⟩,
   ⟨1,[(3,3),(7,7),(10,5),(4,1)],0,[(11,6,6),(9,2,4),(8,2,4),(6,1,2),(5,1,2),(2,0,0),(1,0,0)]⟩,
   ⟨2,[(6,6),(11,7),(7,3),(5,2)],0,[(10,4,5),(9,2,4),(8,2,4),(4,0,1),(3,0,1),(2,0,0),(1,0,0)]⟩,
   ⟨4,[(8,5),(10,7),(11,6),(9,4)],0,[(7,3,3),(6,1,2),(5,1,2),(4,0,1),(3,0,1),(2,0,0),(1,0,0)]⟩] : List (Rim (Fin 8) (Fin 12))).get i

theorem polyCubeRims_valid : ∀ i, Rim.valid (graph polyCubeE) (polyCubeRims i) := by
  decide +kernel

theorem polyCubeRims_distinct : ∀ i j, (polyCubeRims i).edges = (polyCubeRims j).edges → i = j := by
  decide +kernel

theorem polyCubeFaces (R : (graph polyCubeE).PlaneGraph) (c : (graph polyCubeE).Connected) :
    ∃ g : Fin 6 ≃ R.Face, (∀ i e, e ∈ R.boundary (g i) ↔ e ∈ (polyCubeRims i).edges) ∧
      ∀ i, R.faceDegree (g i) = (polyCubeRims i).route.length := by
  apply R.face_table polyCubeRims polyCubeRims_valid polyCubeRims_distinct
  have h := R.euler c
  rw [UGraph.order,UGraph.size,Fintype.card_fin,Fintype.card_fin] at h
  rw [Fintype.card_fin]
  omega

theorem polyCubePlato (R : (graph polyCubeE).PlaneGraph) : R.Plato 4 3 := by
  refine ⟨⟨polyCubePlanar.1,polyCubeThree⟩,polyCubeRegular,?_⟩
  obtain ⟨g,_,d⟩ := polyCubeFaces R polyCubeConnected
  have l : ∀ i, (polyCubeRims i).route.length = 4 := by decide +kernel
  intro U
  obtain ⟨i,rfl⟩ := g.surjective U
  exact (d i).trans (l i)

theorem polyCubeRealized :
    (drawing polyCubeOK).Plato 4 3 ∧ Solid.cube.signature =
      (4,3,(graph polyCubeE).order,(graph polyCubeE).size,(drawing polyCubeOK).faceCount) := by
  have t := (drawing polyCubeOK).euler polyCubeConnected
  change 8 + (drawing polyCubeOK).faceCount = 12 + 2 at t
  have z : (drawing polyCubeOK).faceCount = 6 := by omega
  exact ⟨polyCubePlato _,by rw [z];rfl⟩

end Xu.Grid
