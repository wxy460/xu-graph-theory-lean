import XuGraph.Chapter02.PivotMinors
import XuGraph.Chapter02.FundamentalVectors

namespace Xu
open Matrix Finset
variable {V E I J : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

omit [Fintype E] [DecidableEq E] in
theorem SignedSupport.entries {f : E → ℝ} {S : Finset E} (s : SignedSupport S f) (e : E) :
    SignedUnit (f e) := by
  by_cases m : e ∈ S
  · exact .inr (s.1 _ m)
  exact .inl (s.2 _ m)

namespace DGraph
variable (D : DGraph V E) {F : Finset E} (t : D.underlying.SpanningForest F)

theorem bond_signs (i : F) (e : E) : SignedUnit (D.bondMatrix t i e) := by
  obtain ⟨_,_,_,_,s⟩ := D.bond_rows t i
  exact s.entries e

theorem cycle_signs (i : ↥(Fᶜ : Finset E)) (e : E) : SignedUnit (D.cycleMatrix t i e) := by
  obtain ⟨_,_,_,_,s,_⟩ := D.cycle_rows t i
  exact s.entries e

theorem bond_total : TotallyUnimodular (D.bondMatrix t) := by
  refine complete_rows ?_ Subtype.val (D.bond_identity t)
  apply (D.bond_identity t).row_units (D.bond_basis t) (D.bond_signs t)
  intro S n i
  have h := (D.cut_minor (D.bond_basis t) (by simpa using n)).mp i
  exact ⟨D.bondMatrix h,D.bond_identity h,D.bond_basis h,D.bond_signs h⟩

theorem cycle_total : TotallyUnimodular (D.cycleMatrix t) := by
  refine complete_rows ?_ Subtype.val (D.cycle_identity t)
  apply (D.cycle_identity t).row_units (D.cycle_basis t) (D.cycle_signs t)
  intro S n i
  have h := (D.cycle_minor (D.cycle_basis t) (by simpa only [Fintype.card_coe] using n)).mp i
  obtain ⟨T,u,rfl⟩ : ∃ T : Finset E, D.underlying.SpanningForest T ∧ Tᶜ = S :=
    ⟨Sᶜ,h,compl_compl _⟩
  exact ⟨D.cycleMatrix u,D.cycle_identity u,D.cycle_basis u,D.cycle_signs u⟩

theorem forest_unimodular :
    Unimodular (D.bondMatrix t) ∧ Unimodular (D.cycleMatrix t) :=
  ⟨total_unimodular (D.bond_total t),total_unimodular (D.cycle_total t)⟩

theorem forest_determinants (c : D.Connected) (v : V) :
    (D.bondMatrix t * (D.bondMatrix t)ᵀ).det = (D.treeCount : ℝ) ∧
    (D.cycleMatrix t * (D.cycleMatrix t)ᵀ).det = (D.treeCount : ℝ) ∧
    (D.reducedIncidence v * (D.reducedIncidence v)ᵀ).det = (D.treeCount : ℝ) := by
  have h := D.tree_gram c (D.bond_basis t) (D.forest_unimodular t).1
    (D.cycle_basis t) (D.forest_unimodular t).2
  exact ⟨h.1,h.2,D.matrix_tree c v⟩

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] {B : Matrix I E ℝ} {C : Matrix J E ℝ}

omit [DecidableEq I] [DecidableEq J] [DecidableEq E] in
theorem stacked_size (b : BasisMatrix B D.cutSpace) (d : BasisMatrix C D.cycleSpace) :
    Nonempty ((I ⊕ J) ≃ E) := by
  apply Fintype.card_eq.mp
  rw [(b.stacked d D.direct_sum).index_card,finrank_top,Module.finrank_pi]

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [DecidableEq E] in
theorem stacked_gram (b : BasisMatrix B D.cutSpace) (d : BasisMatrix C D.cycleSpace) :
    stack B C * (stack B C)ᵀ = fromBlocks (B * Bᵀ) 0 0 (C * Cᵀ) := by
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl => rfl
    | inr j => exact D.orthogonal (b.row_mem i) (d.row_mem j)
  | inr i =>
    cases j with
    | inl j => exact (dotProduct_comm _ _).trans (D.orthogonal (b.row_mem j) (d.row_mem i))
    | inr => rfl

theorem stacked_trees (c : D.Connected) (b : BasisMatrix B D.cutSpace) (u : Unimodular B)
    (d : BasisMatrix C D.cycleSpace) (w : Unimodular C) (q : (I ⊕ J) ≃ E) :
    |((stack B C).submatrix id q).det| = (D.treeCount : ℝ) := by
  have h := Binet.minor_square (stack B C) q
  obtain ⟨g,k⟩ := D.tree_gram c b u d w
  rw [D.stacked_gram b d,det_fromBlocks_zero₁₂,g,k,← pow_two] at h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h.symm with e|e <;> rw [e] <;> simp

theorem stacked_incidence (c : D.Connected) (v : V) (d : BasisMatrix C D.cycleSpace)
    (w : Unimodular C) (q : (Cofactor.Rest v ⊕ J) ≃ E) :
    |((stack (D.reducedIncidence v) C).submatrix id q).det| = (D.treeCount : ℝ) :=
  D.stacked_trees c (D.reduced_basis c v) (D.reduced_unimodular v) d w q

end DGraph
end Xu
