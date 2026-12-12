import XuGraph.Chapter03.VertexCuts

namespace Xu.UGraph.Representation
open Finset
open scoped Classical
noncomputable section
variable {V E : Type*} {G : UGraph V E} (R : G.PlaneGraph)
  [Fintype V] [Fintype E]

theorem maximal_loopless (s : G.MaximalPlanar) (n : 3 ≤ G.order) (e : E) : ¬R.dual.Loop e :=
  mt (R.dual_loop e).mp (R.cofacial_nonbridge s _ (R.maximal_faces s n) (R.first_mem e))

theorem face_row (d : ∀ i, ¬G.Bridge i) (U : R.Face) :
    R.dual.vertexCuts U = (R.boundary U).toFinset := by
  ext e
  have m := mt (R.same_face e).mp (d e)
  rw [R.dual.mem_vertexCuts (show R.dual.ends e = s(R.firstFace e,R.secondFace e) from rfl),
    Set.mem_toFinset,R.sides]
  grind

theorem triangle_row (s : G.MaximalPlanar) (n : 3 ≤ G.order) (U : R.Face) :
    Chain.CycleEdges G.step (R.dual.vertexCuts U) := by
  have f := R.maximal_faces s n
  rw [R.face_row (fun i => R.cofacial_nonbridge s _ f (R.first_mem i))]
  obtain ⟨C,i,c⟩ := R.boundary_cycle f U
  have l : (R.boundary U).toFinset.card ≤ C.card := by
    rw [← Set.ncard_eq_toFinset_card',(R.maximal_triangles s n U).2.1]
    exact simple_cycle_length s.1 c
  exact eq_of_subset_of_card_le i l ▸ c

variable [Fintype R.Face] [DecidableEq V] [DecidableEq E]

def innerFaces := (univ : Finset R.Face).erase R.exterior

omit [DecidableEq V] [DecidableEq E] in
theorem mem_innerFaces (U : R.Face) : U ∈ R.innerFaces ↔ R.InteriorFace U := by
  simp only [innerFaces,mem_erase,mem_univ,and_true]
  exact ⟨fun n => by_contra fun h => n (R.exterior_unique.unique h R.exterior_spec),
    fun h e => R.exterior_spec (e ▸ h)⟩

theorem inner_generate (C : Finset E) (c : G.EvenOn C) :
    GeneratedBy R.dual.vertexCuts R.innerFaces C :=
  R.dual.generate_cuts _ ((R.dual_even_cut C).mp c)

omit [DecidableEq V] in
theorem inner_binary_independent (S : Finset R.Face) (s : S ⊆ R.innerFaces)
    (b : binarySum R.dual.vertexCuts S = ∅) : S = ∅ :=
  R.dual.independent_cuts _ R.dual_connected s b

theorem face_basis (m : ∀ U, Chain.CycleEdges G.step (R.dual.vertexCuts U)) :
    G.BinaryBasis R.dual.vertexCuts R.innerFaces ∧ Thin R.dual.vertexCuts R.innerFaces :=
  ⟨binaryBasis_of_total (fun i _ => m i) R.inner_generate R.inner_binary_independent,R.dual.thin_cuts _⟩

theorem maximal_face_cover (s : G.MaximalPlanar) (n : 3 ≤ G.order) :
    G.BinaryBasis R.dual.vertexCuts R.innerFaces ∧ Thin R.dual.vertexCuts R.innerFaces ∧
    Chain.CycleEdges G.step (R.dual.vertexCuts R.exterior) ∧
    ∀ e : E, occurrences R.dual.vertexCuts R.innerFaces e +
      (if e ∈ R.dual.vertexCuts R.exterior then 1 else 0) = 2 := by
  obtain ⟨k,t⟩ := R.face_basis (R.triangle_row s n)
  refine ⟨k,t,R.triangle_row s n _,fun e => ?_⟩
  have f := R.dual.cuts_twice (R.maximal_loopless s n) e
  rw [occurrences,card_filter,← sum_erase_add _ _ (mem_univ R.exterior)] at f
  rw [occurrences,card_filter]
  exact f

end
end Xu.UGraph.Representation
