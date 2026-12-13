import XuGraph.Chapter06.ThreeOrientation
import XuGraph.Chapter06.FaceFlow
import XuGraph.Chapter03.DualTriangulation

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {D H : DGraph V E} {k m : ℕ}
  {x y z : V} {e a : E} {f g : E → ℤ}

namespace UGraph.Representation
variable [Fintype V] [Fintype E] (R : G.PlaneGraph)

theorem triangles_three [DecidableEq V] (h : Triangulation R) (n : 3 ≤ G.order) :
    G.chi ≤ 3 ↔ G.EvenGraph := by
  letI := R.faces_finite
  letI := Fintype.ofFinite R.Face
  have l : G.Loopless := h.1.1
  rw [l.chi_le,(R.dual_color_flow (by decide : 0 < 3)).2,(R.dual_cubic h n).three_flow,
    R.dual_bipartite,and_iff_right (R.maximal_faces h n)]

theorem cubic_faces [DecidableEq V] (h : G.Cubic) :
    (∀ e, ¬G.Bridge e) ∧ R.faceChi ≤ 3 ↔ ∀ U, Even (R.faceDegree U) := by
  haveI := G.vertices
  haveI : Nontrivial V := by
    have a := G.odd_regular_even_order (show Odd 3 by decide) h
    have b := Fintype.card_pos (α := V)
    rw [order,even_iff_two_dvd] at a
    exact Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rw [← R.face_flow_all (by decide : 0 < 3),h.three_flow,R.even_dual,
    and_iff_right (inferInstance : Nontrivial V)]
  simp only [EvenGraph,R.dual_degree]

theorem cubic_faces_iff [DecidableEq V] (h : G.Cubic) (b : ∀ e, ¬G.Bridge e) :
    R.faceChi ≤ 3 ↔ ∀ U, Even (R.faceDegree U) := by
  rw [← R.cubic_faces h,and_iff_right b]

end UGraph.Representation

namespace DGraph
variable [Fintype V] [Fintype E] [DecidableEq V]

theorem ModFlow.color_faces (h : D.ModFlow k f) (a : 0 < k) (R : D.underlying.PlaneGraph)
    (z : ∀ i, (k : ℤ) ∣ f i → D.underlying.Bridge i) :
    R.faceChi ≤ k := by
  letI := R.faces_finite
  letI := Fintype.ofFinite R.Face
  let H := D.acrossFaces R
  obtain ⟨s,t⟩ := D.plane_signs R
  obtain ⟨g,b,r⟩ := h.lift a
  obtain ⟨p,u⟩ := t.potential b.1
  obtain ⟨c,_,q⟩ := residue_colors (D := H) a p R.exterior
  rw [R.face_le,R.face_colorable]
  refine ⟨c,fun x y l w => ?_⟩
  obtain ⟨⟨i,e⟩,n⟩ := (R.dual.simpleCore_adj x y).mp l
  have ng : g i ≠ 0 := by
    intro m
    have d := (R.dual_loop i).mpr (z i ((r i).dvd_iff.mpr (m.symm ▸ dvd_zero _)))
    rw [UGraph.Loop,e,Sym2.mk_isDiag_iff] at d
    exact n d
  have j := (q i).symm
  have eq : c (H.tail i) = c (H.head i) := by
    change s(H.tail i,H.head i) = s(x,y) at e
    rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact w
    exact w.symm
  rw [eq,sub_self] at j
  apply nz_residue _ _ j
  · rw [← abs_ne_zero,u i,sign_size,abs_ne_zero]
    exact ng
  rw [u i,sign_size]
  exact b.2 i

end DGraph

end
end Xu
