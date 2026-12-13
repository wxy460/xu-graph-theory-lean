import XuGraph.Chapter06.DualColoring

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {D H : DGraph V E} {k m : ℕ}
  {x y z : V} {e a : E} {f g : E → ℤ}

namespace UGraph.Representation
variable [Fintype V] [Fintype E] (R : G.PlaneGraph)

theorem dual_color_flow (b : 0 < k) :
    (R.dual.Colorable k ↔ G.HasNZFlow k) ∧ (G.Colorable k ↔ R.dual.HasNZFlow k) := by
  obtain ⟨D,rfl⟩ : ∃ D, G.IsOrientation D := ⟨_,G.orient_valid (fun _ => false)⟩
  letI := R.faces_finite
  letI := Fintype.ofFinite R.Face
  obtain ⟨s,h⟩ := D.plane_signs R
  exact ⟨h.color_iff b,h.other.color_iff b⟩

theorem face_flow (b : 0 < k) (l : ∀ i, ¬G.Bridge i) :
    R.FaceColorable k ↔ G.HasNZFlow k := by
  have n : R.dual.Loopless := fun i t => l i ((R.dual_loop _).mp t)
  letI := R.faces_finite
  rw [← R.face_le,R.bridgeless_chi l,n.chi_le]
  exact (R.dual_color_flow b).1

theorem face_flow_all (b : 0 < k) :
    G.HasNZFlow k ↔ (∀ i, ¬G.Bridge i) ∧ R.faceChi ≤ k :=
  ⟨fun q => ⟨q.no_bridge,R.face_le.mpr ((R.face_flow b q.no_bridge).mpr q)⟩,
    fun h => (R.face_flow b h.1).mp (R.face_le.mp h.2)⟩

theorem four_flow (l : ∀ i, ¬G.Bridge i) : R.faceChi ≤ 4 ↔ G.HasNZFlow 4 :=
  R.face_le.trans (R.face_flow (by decide) l)

end UGraph.Representation

namespace UGraph
variable [Fintype V] [Fintype E]

theorem Planar.five_flow (h : G.Planar) (l : ∀ i, ¬G.Bridge i) : G.HasNZFlow 5 := by
  obtain ⟨R⟩ := h
  exact (R.face_flow_all (by decide)).mpr ⟨l,R.face_five⟩

end UGraph

end
end Xu
