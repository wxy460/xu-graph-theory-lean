import XuGraph.Chapter06.FourRegions

namespace Xu.UGraph.MapFour
open Set FourColor.RealPlane
open scoped Classical
noncomputable section

variable {V E : Type*} {G : UGraph V E} (R : G.PlaneGraph)

theorem covered (U : R.Face) : cover (regions R) (inside R U) :=
  ⟨U,U.anchor_mem,U.anchor_mem⟩

theorem same_region {U W : R.Face} : regions R (inside R U) (inside R W) ↔ U = W := by
  rw [inside_eq]
  exact ⟨fun h => U.eq_of_mem W h W.anchor_mem,by rintro rfl; exact U.anchor_mem⟩

variable [Finite V] [Finite E]

theorem finite_map : FiniteSimpleMap (regions R) := by
  letI := R.faces_finite
  letI := Fintype.ofFinite R.Face
  let n := Fintype.card R.Face
  let e := Fintype.equivFin R.Face
  refine ⟨simple R,n,(fun i => if h : i < n then inside R (e.symm ⟨i,h⟩) else xy.symm 0),?_⟩
  rintro z ⟨U,_,u⟩
  refine ⟨(e U).val,(e U).isLt,?_⟩
  have t : (e U).val < n := (e U).isLt
  simp only [dif_pos t,Fin.eta,e.symm_apply_apply,inside_eq]
  exact u

def middle (e : E) := xy.symm (R.curve e Pieces.mid)

theorem along_edge {U : R.Face} {e : E} :
    FourColor.RealPlane.closure (regions R (inside R U)) (middle R e) ↔ e ∈ R.boundary U := by
  rw [inside_eq,lift_closure]
  constructor
  · intro h
    exact ⟨Pieces.mid,Pieces.mid_inside,h,
      fun i => U.outside (interior_subset i) (R.edge_mem e Pieces.mid)⟩
  exact fun i => R.open_arc_closure i Pieces.mid_inside

theorem not_corner (e : E) : notCorner (regions R) (middle R e) := by
  refine ⟨fun i => if i = 0 then inside R (R.firstFace e) else inside R (R.secondFace e),?_⟩
  rintro z ⟨⟨U,j,_⟩,c⟩
  have i := region_eq R j
  rw [i,← inside_eq] at c
  rcases (R.sides e U).mp ((along_edge R).mp c) with rfl|rfl
  · exact ⟨0,by decide,⟨_,(R.firstFace e).anchor_mem,j⟩,c⟩
  exact ⟨1,by decide,⟨_,(R.secondFace e).anchor_mem,j⟩,c⟩

theorem adjacent {U W : R.Face} (n : U ≠ W) {e : E} (i : e ∈ R.boundary U)
    (j : e ∈ R.boundary W) : Adjacent (regions R) (inside R U) (inside R W) :=
  ⟨fun a => n ((same_region R).mp a),middle R e,not_corner R e,
    (along_edge R).mpr i,(along_edge R).mpr j⟩

theorem transfer {k : ℕ} (c : ColorableWith k (regions R)) : R.FaceColorable k := by
  obtain ⟨K,col,f,h⟩ := c
  have rep (U : R.Face) : ∃ i : Fin k, K (f i) (inside R U) := by
    obtain ⟨i,b,t⟩ := h _ (col.coloring_consistent _ _ (covered R U))
    exact ⟨⟨i,b⟩,t⟩
  choose g u using rep
  refine ⟨g,fun U W n e i j a => ?_⟩
  have b := u U
  rw [a] at b
  exact col.coloring_adjacent (adjacent R n i j) (col.map_trans (col.map_sym b) _ (u W))

theorem of_finite_maps (h : ∀ m, FiniteSimpleMap m → ColorableWith 4 m) : Tait.FourFaces :=
  fun R => R.face_le.mpr (transfer R (h _ (finite_map R)))

end
end Xu.UGraph.MapFour
