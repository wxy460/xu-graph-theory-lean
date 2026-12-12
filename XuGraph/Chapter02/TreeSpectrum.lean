import XuGraph.Chapter02.CharDerivative
import Mathlib.Analysis.Matrix.PosDef

namespace Xu.UGraph
open Matrix Finset Polynomial
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] (G : UGraph V E)

noncomputable def laplaceValues : V → ℝ := G.laplace_psd.1.eigenvalues

theorem laplace_factor :
    G.realLaplace.charpoly = ∏ i, (X - C (G.laplaceValues i)) :=
  G.laplace_psd.1.charpoly_eq

theorem laplace_zero : ∃ i, G.laplaceValues i = 0 := by
  have e : G.realLaplace.det = ∏ i, G.laplaceValues i :=
    G.laplace_psd.1.det_eq_prod_eigenvalues
  rw [G.laplace_det_zero,eq_comm,prod_eq_zero_iff] at e
  simpa using e

theorem laplace_factor_zero (i : V) (z : G.laplaceValues i = 0) :
    G.realLaplace.charpoly = X * ∏ j ∈ univ.erase i, (X - C (G.laplaceValues j)) := by
  rw [G.laplace_factor,← mul_prod_erase _ _ (mem_univ i),z,map_zero,sub_zero]

theorem cofactor_product (e : V → ℝ) (h : G.realLaplace.charpoly = ∏ i, (X - C (e i)))
    (i : V) (z : e i = 0) :
    ∏ j ∈ univ.erase i, e j = ∑ j, Cofactor.value G.realLaplace j j := by
  have b := derivative_charpoly_at_zero G.realLaplace
  rw [h,derivative_zero_factor _ i z] at b
  exact mul_left_cancel₀ (by exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) b

theorem tree_eigen_product (c : G.Connected) (e : V → ℝ)
    (h : G.realLaplace.charpoly = ∏ i, (X - C (e i))) (i : V) (z : e i = 0) :
    ∏ j ∈ univ.erase i, e j = (G.order : ℝ) * G.treeCount := by
  rw [G.cofactor_product e h i z]
  simp [G.real_cofactor_tree c,order]

theorem nonzero_others (c : G.Connected) (e : V → ℝ)
    (h : G.realLaplace.charpoly = ∏ i, (X - C (e i))) (i : V) (z : e i = 0)
    {j : V} (ne : j ≠ i) : e j ≠ 0 := by
  haveI := G.vertices
  have a : 0 < G.order := Fintype.card_pos
  have b := G.treeCount_pos.mpr c
  have p : ∏ j ∈ univ.erase i, e j ≠ 0 := by
    rw [G.tree_eigen_product c e h i z]
    positivity
  exact prod_ne_zero_iff.mp p _ (mem_erase.mpr ⟨ne,mem_univ _⟩)

theorem laplace_positive (c : G.Connected) (i : V) (z : G.laplaceValues i = 0)
    {j : V} (ne : j ≠ i) : 0 < G.laplaceValues j :=
  lt_of_le_of_ne (G.laplace_psd.eigenvalues_nonneg j)
    (G.nonzero_others c _ G.laplace_factor i z ne).symm

theorem spectral_tree (c : G.Connected) :
    (G.treeCount : ℝ) = (∏ i with G.laplaceValues i ≠ 0, G.laplaceValues i) / G.order := by
  obtain ⟨i,z⟩ := G.laplace_zero
  have sub : univ.filter (fun j => G.laplaceValues j ≠ 0) = univ.erase i := by
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_erase,and_true]
    exact ⟨fun h e => h (e ▸ z),fun h => (G.laplace_positive c i z h).ne'⟩
  haveI := G.vertices
  have a : 0 < G.order := Fintype.card_pos
  rw [sub,G.tree_eigen_product c _ G.laplace_factor i z,mul_comm,
    mul_div_cancel_right₀ _ (by positivity)]

theorem complete_laplace_polynomial (h : G.Complete) :
    G.realLaplace.charpoly = X * (X - C (G.order : ℝ))^(G.order-1) := by
  haveI := G.vertices
  have p : 0 < G.order := Fintype.card_pos
  apply Polynomial.funext
  intro x
  have e : Matrix.scalar V x - G.realLaplace =
      (x - (G.order : ℝ)) • (1 : Matrix V V ℝ) + allOnes V ℝ := by
    have a : Matrix.scalar V x = x • (1 : Matrix V V ℝ) := by
      rw [Matrix.scalar_apply]
      ext i j
      simp [diagonal_apply,one_apply]
    rw [a,sub_smul,← G.complete_shift h,shiftedLaplace]
    abel
  rw [eval_charpoly,e,det_shift_ones,eval_mul,eval_pow,eval_sub,eval_X,eval_C]
  change (x-(G.order : ℝ))^G.order + (x-(G.order : ℝ))^(G.order-1)*G.order = _
  have r : (x-(G.order : ℝ))^G.order =
      (x-(G.order : ℝ))^(G.order-1)*(x-(G.order : ℝ)) := by
    rw [← pow_succ,Nat.sub_add_cancel p]
  rw [r]
  ring

end Xu.UGraph
