import XuGraph.Chapter02.TreeSpectrum

namespace Xu
open Matrix Finset Polynomial
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

theorem charpoly_scalar_sub (A : Matrix V V ℝ) (k : ℝ) (e : V → ℝ)
    (h : A.charpoly = ∏ i, (X - C (e i))) :
    (Matrix.scalar V k - A).charpoly = ∏ i, (X - C (k - e i)) := by
  apply Polynomial.funext
  intro x
  have z : Matrix.scalar V x - (Matrix.scalar V k - A) =
      -(Matrix.scalar V (k-x) - A) := by rw [map_sub];abel
  rw [eval_charpoly,z,det_neg,← eval_charpoly,h,eval_prod,eval_prod,← card_univ,← prod_neg]
  refine prod_congr rfl fun j _ => ?_
  simp only [eval_sub,eval_X,eval_C]
  ring

namespace UGraph
variable (G : UGraph V E) {k : ℕ}

noncomputable def adjacencyReal := G.adjMatrix.map (Nat.cast : ℕ → ℝ)

omit [Fintype V] in
theorem adjacency_hermitian : G.adjacencyReal.IsHermitian := by
  show G.adjacencyRealᴴ = G.adjacencyReal
  ext x y
  simp [adjacencyReal,G.adjMatrix_symm y x]

noncomputable def adjValues := G.adjacency_hermitian.eigenvalues

theorem adjacency_factor :
    G.adjacencyReal.charpoly = ∏ i, (X - C (G.adjValues i)) :=
  G.adjacency_hermitian.charpoly_eq

theorem laplace_regular_factor (h : G.Regular k) :
    G.realLaplace.charpoly = ∏ i, (X - C (k - G.adjValues i)) := by
  have z : G.realLaplace = Matrix.scalar V (k : ℝ) - G.adjacencyReal := by
    ext x y
    rw [Matrix.scalar_apply]
    simp [G.laplace_entry,diagonal_apply,adjacencyReal,h x]
  rw [z,charpoly_scalar_sub _ _ _ G.adjacency_factor]

theorem regular_principal (h : G.Regular k) : ∃ i, G.adjValues i = k := by
  have z : G.realLaplace.charpoly.eval 0 = 0 := by
    rw [eval_charpoly,map_zero,zero_sub,det_neg,G.laplace_det_zero,mul_zero]
  rw [G.laplace_regular_factor h,eval_prod,prod_eq_zero_iff] at z
  obtain ⟨i,_,m⟩ := z
  rw [eval_sub,eval_X,eval_C,zero_sub,neg_eq_zero,sub_eq_zero] at m
  exact ⟨i,m.symm⟩

theorem regular_adj_max (h : G.Regular k) (i : V) : G.adjValues i ≤ k := by
  have z : G.realLaplace.charpoly.eval (k - G.adjValues i) = 0 := by
    rw [G.laplace_regular_factor h,eval_prod]
    exact prod_eq_zero (mem_univ i) (by simp)
  rw [G.laplace_factor,eval_prod,prod_eq_zero_iff] at z
  obtain ⟨j,_,m⟩ := z
  rw [eval_sub,eval_X,eval_C,sub_eq_zero] at m
  apply sub_nonneg.mp
  rw [m]
  exact G.laplace_psd.eigenvalues_nonneg _

theorem regular_max_simple (c : G.Connected) (h : G.Regular k) :
    ∃! i, G.adjValues i = k := by
  obtain ⟨i,m⟩ := G.regular_principal h
  refine ⟨i,m,fun j b => by_contra fun ne => ?_⟩
  exact G.nonzero_others c _ (G.laplace_regular_factor h) i (sub_eq_zero.mpr m.symm) ne
    (sub_eq_zero.mpr b.symm)

noncomputable def adjMultiplicity (r : ℝ) := #{i | G.adjValues i = r}

theorem regular_trees (c : G.Connected) (h : G.Regular k) :
    (G.treeCount : ℝ) =
      (∏ r ∈ (univ.image G.adjValues).erase (k : ℝ), (k-r)^G.adjMultiplicity r) / G.order := by
  obtain ⟨i,z,u⟩ := G.regular_max_simple c h
  have m : ∀ j ∈ univ.erase i, G.adjValues j ∈ (univ.image G.adjValues).erase (k : ℝ) :=
    fun j hj => mem_erase.mpr ⟨fun e => (mem_erase.mp hj).1 (u _ e),mem_image_of_mem _ (mem_univ _)⟩
  have p : (∏ r ∈ (univ.image G.adjValues).erase (k : ℝ), (k-r)^G.adjMultiplicity r) =
      ∏ j ∈ univ.erase i, (k-G.adjValues j) := by
    rw [← prod_fiberwise_of_maps_to m (fun j => (k : ℝ)-G.adjValues j)]
    refine prod_congr rfl fun r mr => ?_
    have eq : (univ.erase i).filter (fun j => G.adjValues j = r) =
        univ.filter (fun j => G.adjValues j = r) := by
      ext j
      simp only [mem_filter,mem_erase,mem_univ,and_true,true_and]
      exact and_iff_right_of_imp fun b e => (mem_erase.mp mr).1 (b.symm.trans (e ▸ z))
    rw [eq,adjMultiplicity,← prod_const]
    exact prod_congr rfl (fun _ hj => by rw [(mem_filter.mp hj).2])
  haveI := G.vertices
  have a : 0 < G.order := Fintype.card_pos
  rw [p,G.tree_eigen_product c _ (G.laplace_regular_factor h) i (sub_eq_zero.mpr z.symm),
    mul_comm,mul_div_cancel_right₀ _ (by positivity)]

end UGraph
end Xu
