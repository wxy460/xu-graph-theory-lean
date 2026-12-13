import XuGraph.Chapter06.UnitCircuits
import XuGraph.Chapter04.SignedDual
import XuGraph.Chapter03.DualSpaces
import XuGraph.Chapter02.ForestSize

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {D H : DGraph V E} {k m : ℕ}
  {x y z : V} {e a : E} {f g : E → ℤ}

namespace DGraph
variable {K : DGraph W E} {s : E → ℝ}
  [Fintype V] [Fintype W] [Fintype E] [DecidableEq V] [DecidableEq W]

theorem Coherent.other (h : D.Coherent K s) : K.Coherent D s := by
  obtain ⟨u,t⟩ := h
  refine ⟨u,le_antisymm ?_ ?_⟩
  · rintro _ ⟨a,p,rfl⟩
    rw [D.cycle_orthogonal]
    intro b q
    have z : switch s u b ∈ K.cycleSpace := t ▸
      (show switch s u b ∈ D.cutSpace.map (switch s u).toLinearMap from ⟨b,q,rfl⟩)
    rw [← K.orthogonal p z]
    apply sum_congr rfl
    intro i _
    change b i * (s i * a i) = a i * (s i * b i)
    ring
  intro b q
  refine ⟨_,K.mem_cutSpace.mpr (Coherent.dual D K ⟨u,t⟩ q),?_⟩
  funext i
  change s i * (s i * b i) = b i
  rcases u i with m|m <;> simp [m]

omit [Fintype W] in
theorem Coherent.image (h : D.Coherent K s) (p : V → ℝ) :
    K.CycleVector (fun i => s i * D.potentialDiff p i) := by
  obtain ⟨u,t⟩ := h
  rw [← K.mem_cycleSpace,← t]
  exact ⟨_,D.mem_cutSpace.mpr ⟨p,rfl⟩,rfl⟩

theorem plane_signs (D : DGraph V E) (R : D.underlying.PlaneGraph)
    [Fintype R.Face] [DecidableEq R.Face] :
    ∃ s, (D.acrossFaces R).Coherent D s := by
  apply (D.acrossFaces R).coherent_of_cycles D (D.across_connected R)
  · rw [D.cycle_dimension,← D.component_count_underlying]
    change D.underlying.cycleRank = R.dual.order - 1
    rw [R.dual_order,R.faces_cycle_rank,Nat.add_sub_cancel]
  intro v
  let H := D.acrossFaces R
  have cut : R.dual.CutEdges (R.dual.cutFin {v}) := ⟨{v},fun _ => R.dual.mem_cutFin⟩
  obtain ⟨f,b,q⟩ := even_signed (D := D) ((R.dual_even_cut _).mpr cut)
  refine ⟨f,b,fun i => ?_⟩
  have iff : i ∈ R.dual.cutFin {v} ↔ H.Inc i v ∧ H.tail i ≠ H.head i := by
    rw [R.dual.mem_cutFin,R.dual.sides
      (show R.dual.ends i = s(H.tail i,H.head i) from rfl)]
    simp only [Set.mem_singleton_iff,Inc]
    grind
  split
  · exact q.1 _ (iff.mpr ‹_›)
  exact q.2 _ (mt iff.mp ‹_›)

end DGraph

end
end Xu
