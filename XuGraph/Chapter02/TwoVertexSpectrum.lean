import XuGraph.Chapter02.RegularTrees
import XuGraph.Chapter01.WhitneySmall

namespace Xu.UGraph.Whitney
open Matrix Polynomial

theorem single_edge_complete : edgeOnly.Complete := by
  refine ⟨isolated_exception.1,?_⟩
  change ∀ x y : Fin 2, x ≠ y → ∃ e, edgeOnly.ends e = s(x,y)
  decide

theorem single_edge_trees : edgeOnly.treeCount = 1 := by
  rw [edgeOnly.cayley single_edge_complete (by decide)]
  decide

theorem single_edge_polynomial : edgeOnly.realLaplace.charpoly = X * (X - 2) := by
  have z : edgeOnly.laplace = !![1,-1;-1,1] := by apply Matrix.ext;decide
  apply Polynomial.funext
  intro x
  rw [eval_charpoly,Matrix.scalar_apply,Matrix.det_fin_two]
  simp [realLaplace,z]
  ring

theorem tree_not_eigenvalue : edgeOnly.Simple ∧ edgeOnly.Connected ∧
    ¬edgeOnly.realLaplace.charpoly.IsRoot (edgeOnly.treeCount : ℝ) := by
  refine ⟨single_edge_complete.1,edgeOnly.complete_connected single_edge_complete,?_⟩
  rw [single_edge_trees,single_edge_polynomial,IsRoot]
  norm_num

theorem regular_laplace_above_degree : edgeOnly.Regular 1 ∧
    ∃ μ : ℝ, edgeOnly.realLaplace.charpoly.IsRoot μ ∧ 1 < μ := by
  refine ⟨?_,2,?_,by norm_num⟩
  · unfold Regular
    decide
  rw [single_edge_polynomial,IsRoot]
  norm_num

theorem derivative_mismatch :
    (derivative edgeOnly.realLaplace.charpoly).eval 0 = -2 ∧
    (derivative (Cofactor.minor edgeOnly.realLaplace 0).charpoly).eval 0 = 1 := by
  constructor
  · rw [single_edge_polynomial]
    norm_num [derivative_mul]
  have card : Fintype.card (Cofactor.Rest (0 : Fin 2)) = 1 := by decide
  haveI : Unique (Cofactor.Rest (0 : Fin 2)) :=
    (Fintype.card_eq_one_iff_nonempty_unique.mp card).some
  haveI (i : Cofactor.Rest (0 : Fin 2)) : IsEmpty (Cofactor.Rest i) :=
    ⟨fun a => a.property (Subsingleton.elim _ _)⟩
  rw [derivative_principal]
  simp [charpoly,det_isEmpty]

end Xu.UGraph.Whitney
