import XuGraph.Chapter02.RankOneDet
import XuGraph.Chapter01.CompleteSpectrum

namespace Xu
open Matrix Finset
variable {V E : Type*}

namespace UGraph
variable (G : UGraph V E) [Fintype V] [DecidableEq V] [Fintype E]

noncomputable def shiftedLaplace := G.realLaplace + allOnes V ℝ

omit [Fintype V] in
theorem laplace_transpose_real : G.realLaplaceᵀ = G.realLaplace :=
  congrArg (fun M : Matrix V V ℤ => M.map (Int.castRingHom ℝ)) G.laplace_transpose

theorem laplace_sum_real (x : V) : ∑ j, G.realLaplace x j = 0 := by
  simp [realLaplace,← Int.cast_sum,G.laplace_sum]

theorem laplace_det_zero : G.realLaplace.det = 0 := by
  haveI := G.vertices
  rw [← det_transpose]
  exact column_sum_zero _ G.laplace_sum_real

theorem det_ones_laplace (c : G.Connected) :
    G.shiftedLaplace.det = (G.order : ℝ)^2 * G.treeCount := by
  have j : allOnes V ℝ = vecMulVec (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) := by
    ext;simp [allOnes,vecMulVec_apply]
  have a (i j : V) : G.realLaplace.adjugate j i = (G.treeCount : ℝ) := G.real_cofactor_tree c i j
  rw [shiftedLaplace,j,rank_one_det,G.laplace_det_zero]
  simp [a,order,pow_two,mul_assoc]

theorem tree_count_shift (c : G.Connected) :
    (G.treeCount : ℝ) = (allOnes V ℝ + G.realLaplace).det / (G.order : ℝ)^2 := by
  haveI := G.vertices
  have pos : 0 < G.order := Fintype.card_pos
  rw [add_comm,show G.realLaplace + allOnes V ℝ = G.shiftedLaplace from rfl,
    G.det_ones_laplace c,mul_comm,mul_div_cancel_right₀ _ (by positivity)]

omit [Fintype V] in
theorem laplace_entry (x y : V) :
    G.realLaplace x y = (if x = y then (G.degree x : ℝ) else 0) - G.adjMatrix x y := by
  simp [realLaplace,laplace,diagonal_apply]

omit [Fintype V] in
theorem adjacent_entry (s : G.Simple) {x y : V} (a : G.Adj x y) : G.adjMatrix x y = 1 :=
  (G.simple_adj_value s _ _).resolve_left ((G.adj_pos _ _).mpr a).ne'

omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem complete_connected (h : G.Complete) : G.Connected := by
  intro x y
  by_cases e : x = y
  · subst y; exact .refl
  exact .single (h.2 x y e)

theorem complete_shift (h : G.Complete) :
    G.shiftedLaplace = (G.order : ℝ) • (1 : Matrix V V ℝ) := by
  haveI := G.vertices
  have pos : 1 ≤ G.order := Fintype.card_pos
  ext x y
  rw [shiftedLaplace,Matrix.add_apply,G.laplace_entry,allOnes,of_apply,smul_apply,
    smul_eq_mul,one_apply]
  by_cases eq : x = y
  · subst y
    simp [G.simple_diag h.1,G.complete_degree h,Nat.cast_sub pos]
  simp [eq,G.adjacent_entry h.1 (h.2 x y eq)]

theorem cayley (h : G.Complete) (n : 2 ≤ G.order) :
    G.treeCount = G.order ^ (G.order - 2) := by
  have e := G.det_ones_laplace (G.complete_connected h)
  rw [G.complete_shift h,det_smul,det_one,mul_one] at e
  have he : (G.order : ℝ)^G.order = (G.order : ℝ)^2 * G.treeCount := e
  have b : 0 < G.order := by omega
  have ans : (G.treeCount : ℝ) = (G.order : ℝ)^(G.order - 2) := by
    apply mul_left_cancel₀ (show (G.order : ℝ)^2 ≠ 0 by positivity)
    rw [← he,← pow_add,Nat.add_sub_of_le n]
  exact_mod_cast ans

end UGraph

theorem DGraph.tournament_trees [Fintype V] [Fintype E] (D : DGraph V E)
    (h : D.Tournament) (n : 2 ≤ D.order) : D.treeCount = D.order ^ (D.order-2) := by
  classical
  exact D.underlying.cayley h n

end Xu
