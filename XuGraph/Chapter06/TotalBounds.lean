import XuGraph.Chapter06.ColorExamples
import XuGraph.Chapter06.EdgeConventions

namespace Xu.UGraph
open Set
open scoped Classical
variable {V E W F : Type*} {G : UGraph V E} {k m r : ℕ} {x y z : V} {e f : E} {c : E → Fin k}

variable [Fintype V] [Fintype E] [DecidableEq V]

theorem PartColor.one {s : G.Simple} {p : V → Fin 1} {n : ℕ}
    (a : EqualParts (G.toSimpleGraph s) p n) : G.ClassOne ∧ G.chiEdge = 0 ∧ ¬G.ClassTwo := by
  have d : G.maxDegree = 0 := by rw [G.regular_max (PartColor.regular a)]; simp
  have c : G.chiEdge = 0 := by
    apply G.edge_zero.mpr
    constructor
    intro e
    obtain ⟨⟨x,y⟩,h⟩ := Sym2.mk_surjective (G.ends e)
    exact (a.1.2 x y).mp (show G.Adj x y from ⟨e,h.symm⟩) (Subsingleton.elim _ _)
  exact ⟨⟨s,c.trans d.symm⟩,c,fun h => by have := h.2; omega⟩

theorem Complete.total_misprint (s : G.Complete) (n : ℕ) :
    (G.order = 2*n → G.chiTotal ≠ 2*n) ∧ (G.order = 2*n+1 → G.chiTotal ≠ 2*n+2) := by
  constructor
  · intro a
    rw [(s.total_indices n).1 a]
    omega
  intro a
  rw [(s.total_indices n).2 a]
  omega

theorem Complete.total_conjecture (s : G.Complete) : G.TotalConjecture :=
  fun _ => Simple.dense_total s.1 (by rw [G.regular_max (G.complete_degree s)];omega)

theorem Simple.dense_total_index (s : G.Simple) (h : G.order - 2 ≤ G.maxDegree) : G.TotalIndexBound :=
  (Simple.dense_total s h).trans (Nat.add_le_add_right (vizing s).1 2)

theorem TotalIndexBound.test (s : G.Simple) :
    G.TotalIndexBound ↔ (G.ClassOne → G.TotalConjecture) ∧
      (G.ClassTwo → G.chiTotal ≤ G.maxDegree + 3) := by
  refine ⟨fun h => ⟨fun i => (ClassOne.total_iff i).mp h,fun j => (ClassTwo.total_iff j).mp h⟩,?_⟩
  intro h
  rcases (Simple.classify s) with i|j
  · exact (ClassOne.total_iff i).mpr (h.1 i)
  exact (ClassTwo.total_iff j).mpr (h.2 j)

end Xu.UGraph
