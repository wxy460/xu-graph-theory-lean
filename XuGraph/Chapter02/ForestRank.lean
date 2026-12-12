import XuGraph.Chapter02.BasisMatrix

namespace Xu.DGraph
open Matrix Finset

variable {V E I : Type*} (D : DGraph V E) [DecidableEq V] [Fintype V] [Fintype E] [Fintype I]
    {A : Matrix I E ℝ}

theorem spanning_rank (a : BasisMatrix A D.cutSpace) {S : Finset E}
    (h : D.underlying.SpanningForest S) : S.card = A.rank := by
  rw [rank_eq_finrank_span_row,a.2,D.cut_dimension]
  have s := D.underlying.spanning_size h
  rw [D.component_count_underlying] at s
  change S.card + D.components = D.order at s
  omega

theorem largest_columns (a : BasisMatrix A D.cutSpace) (S : Finset E)
    (i : LinearIndependent ℝ (columnsOn A S).col) :
    S.card ≤ A.rank ∧ (S.card = A.rank ↔ D.underlying.SpanningForest S) := by
  obtain ⟨F,b,h⟩ := D.underlying.extend_forest ((D.cut_columns a S).mp i)
  have z := D.spanning_rank a h
  exact ⟨(card_le_card b).trans_eq z,fun e =>
    (eq_of_subset_of_card_le b (z.trans e.symm).le).symm ▸ h,D.spanning_rank a⟩

theorem forest_rank_max (a : BasisMatrix A D.cutSpace) :
    IsGreatest {n | ∃ S : Finset E, (D.underlying.onEdges S).Forest ∧ S.card = n} A.rank := by
  obtain ⟨F,h⟩ := D.underlying.spanning_forest_exists
  refine ⟨⟨F,h.1,D.spanning_rank a h⟩,?_⟩
  rintro _ ⟨S,i,rfl⟩
  exact (D.largest_columns a S ((D.cut_columns a S).mpr i)).1

end Xu.DGraph
