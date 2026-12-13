import XuGraph.Chapter06.WheelColors
import XuGraph.Chapter03.OuterFaceExamples

namespace Xu.UGraph
open Set
open scoped Classical
noncomputable section
variable {V E : Type*} {G : UGraph V E}

def Representation.Configuration [Fintype V] [Fintype E] (R : G.PlaneGraph) :=
  ∀ U, U ≠ R.exterior → R.faceDegree U = 3

theorem Connected.apex_robust (h : G.Connected) : G.apex.Robust univ := by
  have j {T : Set (Option V)} (a : none ∈ T) : G.apex.Joined T := by
    intro P p x m y n v
    have f (z) (w : z ∈ T) : P none ↔ P z := by
      cases z with
      | none => rfl
      | some z => exact p _ a _ w (G.apex_link z)
    exact (f _ n).mp ((f _ m).mpr v)
  refine ⟨⟨none,trivial⟩,j trivial,?_⟩
  rintro (_|z)
  · refine G.apex.joined_of_reach some G.Adj (fun x => ⟨trivial,by simp⟩) ?_ ?_ h
    · rintro (_|i) t
      · exact (t.2 rfl).elim
      exact ⟨i,rfl⟩
    · exact fun x y a => (G.apex_adj x y).mpr a
  exact j ⟨trivial,by simp⟩

namespace Wheel

theorem configuration (n : ℕ) :
    ∃ R : (wheel n).PlaneGraph, R.Configuration ∧
      ∀ e, e ∈ R.boundary R.exterior ↔ e ∈ ringEdges n := by
  obtain ⟨R,w⟩ := (planar n).some.exterior_cycle (simple n)
    (hamilton_connected _ (rim_hamiltonian n)).apex_robust (rim_peripheral n)
  refine ⟨R,?_,w⟩
  obtain ⟨f,h⟩ := R.peripheral_table (faces n) (peripheral n) (distinct n)
    ((order n).trans (face_count n R).symm)
  obtain ⟨j⟩ := self_dual n R
  have l : R.dual.Loopless := (j.coloring_iff.mp (show (wheel n).Loopless from (simple n).1).chi_spec.1).loopless
  have t : f none = R.exterior := by
    have eq : faces n none = faces n (f.symm R.exterior) := by
      ext e
      rw [← h (f.symm R.exterior),f.apply_symm_apply,w];rfl
    exact (congrArg f (distinct n eq)).trans (f.apply_symm_apply _)
  intro U v
  obtain ⟨_|i,rfl⟩ := f.surjective U
  · exact (v t).elim
  rw [R.boundary_no_bridge _ (fun e _ k => l e ((R.dual_loop e).mpr k)),
    show R.boundary (f (some i)) = (↑(faces n (some i)) : Set _) from Set.ext (fun e => h _ e),
    Set.ncard_coe_finset]
  simp [faces,edge,spoke]

end Wheel
end
end Xu.UGraph
