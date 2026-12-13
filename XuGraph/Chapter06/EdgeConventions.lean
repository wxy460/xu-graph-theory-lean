import XuGraph.Chapter06.EdgeExamples
import XuGraph.Chapter06.UniqueEdges
import XuGraph.Chapter06.CubicColors
import XuGraph.Chapter01.Boundary

namespace Xu.UGraph
open Set
open scoped Classical
variable {V E W F : Type*} {G : UGraph V E} {k m r : ℕ} {x y z : V} {e f : E} {c : E → Fin k}

theorem edge_zero [Finite E] (G : UGraph V E) : G.chiEdge = 0 ↔ IsEmpty E := by
  rw [← Nat.le_zero,chiEdge_le]
  exact ⟨fun ⟨c,_⟩ => ⟨fun e => Fin.elim0 (c e)⟩,
    fun _ => ⟨isEmptyElim,fun e => isEmptyElim e⟩⟩

theorem single_complete :
    singletonGraph.Complete ∧ singletonGraph.order = 1 ∧ singletonGraph.chiEdge = 0 :=
  ⟨⟨singleton_no_pair.1,fun _ _ d => absurd (Subsingleton.elim _ _) d⟩,by simp [order],
    singletonGraph.edge_zero.mpr inferInstance⟩

theorem labelled_change (p : G.EdgeColoring k c) (i j : Fin k) (n : i ≠ j)
    (s : Function.Surjective c) :
    ∃ d, G.EdgeColoring k d ∧ colorClass c i ≠ colorClass d i := by
  obtain ⟨e,t⟩ := s i
  refine ⟨Equiv.swap i j ∘ c,fun _ _ a h => p _ _ a ((Equiv.swap i j).injective h),?_⟩
  intro r
  have q : e ∈ colorClass (Equiv.swap i j ∘ c) i := r ▸ (show e ∈ colorClass c i from t)
  change (Equiv.swap i j ∘ c) e = i at q
  simp [t,n.symm] at q

theorem petersen_vacuous :
    (∀ c d, petersen.EdgeColoring 3 c → petersen.EdgeColoring 3 d →
       ∀ i, colorClass c i = colorClass d i) ∧ ¬ petersen.Hamiltonian := by
  have a : ¬ petersen.EdgeColorable 3 := by rw [← chiEdge_le,Figure67.minimum.2];decide
  refine ⟨fun _ _ p => (a ⟨_,p⟩).elim,fun h => ?_⟩
  have t := cubic_hamilton petersen_girth.2.1 petersen_girth.1.1 h
  rw [Figure67.minimum.2] at t
  contradiction

end Xu.UGraph
