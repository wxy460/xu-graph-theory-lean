import XuGraph.Chapter06.RimThree

namespace Xu.UGraph
open scoped Classical
variable {V E : Type*} {G : UGraph V E} {x y z v w u t : V} {e f g r : E} {C : Set E}

namespace Representation
open Set
variable (R : G.PlaneGraph) [Fintype V] [Fintype E]

theorem face_boundary_injective (h : 3 ≤ R.faceCount) : Function.Injective R.boundary := by
  letI := R.faces_finite
  intro U W q
  by_contra n
  have others : ({U,W} : Set R.Face)ᶜ.Nonempty := by
    by_contra d
    have sub : (univ : Set R.Face) ⊆ {U,W} := by
      intro X _
      by_contra r
      exact d ⟨X,r⟩
    have z := ncard_le_ncard sub
    rw [ncard_univ,ncard_pair n] at z
    exact (by omega : ¬ R.faceCount ≤ 2) z
  obtain ⟨e,b⟩ := R.dual.connected_iff_cut.mp R.dual_connected {U,W}
    ⟨U,mem_insert ..⟩ others
  have j : e ∈ R.boundary U ↔ e ∈ R.boundary W := by rw [q]
  rw [R.sides,R.sides] at j
  rw [R.dual_cross,mem_insert_iff,mem_singleton_iff,mem_insert_iff,mem_singleton_iff] at b
  grind

theorem common_of_small_faces (h : 3 ≤ R.faceCount) (s : G.Simple) (q : G.ends e = s(x,y))
    (d : R.faceDegree (R.firstFace e) = 3) (d' : R.faceDegree (R.secondFace e) = 3) :
    ∃ z t, G.Adj x z ∧ G.Adj y z ∧ G.Adj x t ∧ G.Adj y t ∧ z ≠ t := by
  obtain ⟨z,_,_,a⟩ := R.three_rim (by omega) s d (R.first_mem e) q
  obtain ⟨t,_,_,b⟩ := R.three_rim (by omega) s d' (R.second_mem e) q
  refine ⟨z,t,a.common.1,a.common.2,b.common.1,b.common.2,?_⟩
  rintro rfl
  exact a.not_bridge s ((R.same_face e).mp (R.face_boundary_injective h (a.unique b s)))

noncomputable def longSides (e : E) : ℕ :=
  (if R.faceDegree (R.firstFace e) = 3 then 0 else 1) +
    (if R.faceDegree (R.secondFace e) = 3 then 0 else 1)

theorem longSides_pos (h : 3 ≤ R.faceCount) (s : G.Simple) (q : G.ends e = s(x,y))
    (d : ∀ z t, G.Adj x z → G.Adj y z → G.Adj x t → G.Adj y t → z = t) :
    1 ≤ R.longSides e := by
  unfold longSides
  split_ifs with a b
  · obtain ⟨z,t,i,j,p,q,n⟩ := R.common_of_small_faces h s q a b
    exact (n (d z t i j p q)).elim
  all_goals omega

end Representation

end Xu.UGraph
