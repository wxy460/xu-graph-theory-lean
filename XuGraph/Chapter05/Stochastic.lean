import XuGraph.Chapter05.Matching
import Mathlib.Analysis.Convex.Birkhoff

namespace Xu
open Finset
variable {X Y : Type*} [Fintype X] [Fintype Y] {Q : Matrix X Y ℝ}

structure UnitSums (Q : Matrix X Y ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ Q i j
  row : ∀ i, ∑ j, Q i j = 1
  col : ∀ j, ∑ i, Q i j = 1

namespace UnitSums

theorem square (h : UnitSums Q) : Fintype.card X = Fintype.card Y := by
  have t : (Fintype.card X : ℝ) = Fintype.card Y := calc
    _ = ∑ i, ∑ j, Q i j := by simp [h.row]
    _ = ∑ j, ∑ i, Q i j := sum_comm
    _ = _ := by simp [h.col]
  exact_mod_cast t

noncomputable def support (Q : Matrix X Y ℝ) (i : X) := univ.filter (fun j => 0 < Q i j)

theorem neighbors [DecidableEq Y] (h : UnitSums Q) (S : Finset X) :
    S.card ≤ (S.biUnion (support Q)).card := by
  let U := S.biUnion (support Q)
  have m (i) (a : i ∈ S) : ∑ j ∈ U, Q i j = 1 := by
    rw [← h.row i]
    refine sum_subset (subset_univ _) fun j _ n => le_antisymm (le_of_not_gt ?_) (h.nonneg _ _)
    exact fun p => n (mem_biUnion.mpr ⟨i,a,mem_filter.mpr ⟨mem_univ j,p⟩⟩)
  have t : (S.card : ℝ) ≤ U.card := calc
    _ = ∑ i ∈ S, ∑ j ∈ U, Q i j := by rw [sum_congr rfl m]; simp
    _ ≤ ∑ i, ∑ j ∈ U, Q i j := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun _ _ _ => sum_nonneg fun _ _ => h.nonneg _ _
    _ = _ := by rw [sum_comm]; simp [h.col]
  exact_mod_cast t

theorem positive (h : UnitSums Q) : ∃ e : X ≃ Y, ∀ i, 0 < Q i (e i) := by
  classical
  obtain ⟨e,p⟩ := (marriage _ h.square).mpr h.neighbors
  exact ⟨e,fun i => (mem_filter.mp (p i)).2⟩

theorem reindex [DecidableEq X] (h : UnitSums Q) (e : X ≃ Y) :
    Q.submatrix id e ∈ doublyStochastic ℝ X := by
  refine mem_doublyStochastic_iff_sum.mpr ⟨fun i j => h.nonneg i (e j),fun i => ?_,
    fun j => h.col (e j)⟩
  exact (e.sum_comp (Q i)).trans (h.row i)

theorem decompose [DecidableEq X] (h : UnitSums Q) (e : X ≃ Y) :
    ∃ w : Equiv.Perm X → ℝ, (∀ σ, 0 ≤ w σ) ∧ ∑ σ, w σ = 1 ∧
      (∑ σ, w σ • σ.permMatrix ℝ) = Q.submatrix id e :=
  exists_eq_sum_perm_of_mem_doublyStochastic (h.reindex e)

end UnitSums
end Xu
