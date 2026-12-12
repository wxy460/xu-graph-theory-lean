import XuGraph.Chapter02.Cayley
import XuGraph.Chapter01.EulerExamples

namespace Xu.UGraph
open Matrix Finset
variable (V W : Type*) [Nonempty V] [Nonempty W] [Fintype V] [Fintype W]
  [DecidableEq V] [DecidableEq W]

theorem biclique_shift :
    (completeBipartite V W).shiftedLaplace =
      Matrix.fromBlocks ((Fintype.card W : ℝ) • (1 : Matrix V V ℝ) + allOnes V ℝ)
        0 0 ((Fintype.card V : ℝ) • (1 : Matrix W W ℝ) + allOnes W ℝ) := by
  ext x y
  rw [shiftedLaplace,Matrix.add_apply,laplace_entry]
  cases x <;> cases y <;>
    simp only [left_degree,right_degree] <;>
    simp [adjMatrix,Fintype.sum_prod_type,completeBipartite,ite_and,allOnes,one_apply,mul_ite]

theorem biclique_trees :
    (completeBipartite V W).treeCount =
      Fintype.card V ^ (Fintype.card W-1) * Fintype.card W ^ (Fintype.card V-1) := by
  have e := (completeBipartite V W).det_ones_laplace (completeBipartite_connected V W)
  rw [biclique_shift,det_fromBlocks_zero₁₂,det_shift_ones,det_shift_ones,
    order,Fintype.card_sum,Nat.cast_add] at e
  have a : 0 < Fintype.card V := Fintype.card_pos
  have b : 0 < Fintype.card W := Fintype.card_pos
  have shift (c : ℝ) (n : ℕ) (p : 0 < n) : c^n = c^(n-1)*c := by
    rw [← pow_succ,Nat.sub_add_cancel p]
  have res : ((completeBipartite V W).treeCount : ℝ) =
      (Fintype.card V : ℝ)^(Fintype.card W-1) * (Fintype.card W : ℝ)^(Fintype.card V-1) := by
    apply mul_left_cancel₀ (show ((Fintype.card V : ℝ)+Fintype.card W)^2 ≠ 0 by positivity)
    rw [← e,shift _ _ a,shift (Fintype.card V : ℝ) _ b]
    ring
  exact_mod_cast res

end Xu.UGraph
