import XuGraph.Chapter06.FourAdjacency
import XuGraph.Chapter06.FaceFlow
import FourColor
import XuGraph.Chapter06.Reducible

namespace Xu.UGraph.MapFour

theorem four : Tait.FourFaces :=
  of_finite_maps FourColor.RealPlane.four_color_finite

theorem face_coloring {V E : Type*} [Fintype V] [Fintype E] {G : UGraph V E} (R : G.PlaneGraph) :
    R.FaceColorable 4 :=
  transfer R (FourColor.RealPlane.four_color_finite _ (finite_map R))

theorem plane_flow {V E : Type*} [Fintype V] [Fintype E] {G : UGraph V E} (p : G.Planar) :
    G.HasNZFlow 4 ↔ ∀ i, ¬G.Bridge i := by
  obtain ⟨R⟩ := p
  exact ⟨fun h => h.no_bridge,fun h => (R.face_flow (by decide) h).mp (face_coloring R)⟩

theorem points : Tait.FourPoints := Tait.faces_points.mp four

theorem cubic : Tait.CubicEdges := Tait.tait.mp four

theorem three_connected : Tait.ThreeEdges := Tait.tait_three.mp four

theorem no_minimum {V E : Type} [Fintype V] [Fintype E] {G : UGraph V E} :
    ¬G.MinimumFour := fun h => h.2.2.1 (points G h.2.1 h.1.1)

theorem all_reducible (C : DiskPattern) : C.Reducible :=
  fun _ m => (no_minimum m).elim

theorem fifth : (DiskPattern.round 2).Reducible := DiskPattern.last_iff.mpr points

end Xu.UGraph.MapFour
