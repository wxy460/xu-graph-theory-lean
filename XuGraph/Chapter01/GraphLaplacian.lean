import XuGraph.Chapter01.MatrixDegrees

namespace Xu
open Matrix Finset
variable {V E : Type*} [DecidableEq V] [Fintype E]

def UGraph.laplace (G : UGraph V E) : Matrix V V ℤ :=
  diagonal (fun x => (G.degree x : ℤ)) - G.adjMatrix.map Nat.cast

theorem DGraph.laplace_eq (D : DGraph V E) :
    D.underlying.laplace = D.incidence * D.incidenceᵀ := by
  ext x y
  simp only [UGraph.laplace,sub_apply,diagonal_apply,map_apply,underlying_adjacency,
    underlying_degree,degree,outDegree,inDegree,adj_entry,← sum_add_distrib,
    Nat.cast_sum,Nat.cast_add,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,
    Matrix.mul_apply,transpose_apply,incidence,of_apply]
  split
  · subst y
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro e _
    split_ifs <;> first | rfl | grind
  rw [zero_sub,← sum_neg_distrib]
  apply sum_congr rfl
  intro e _
  split_ifs <;> first | rfl | grind

theorem UGraph.IsOrientation.laplace_eq {G : UGraph V E} {D : DGraph V E}
    (h : G.IsOrientation D) : D.incidence * D.incidenceᵀ = G.laplace := by
  change D.underlying = G at h
  rw [← D.laplace_eq,h]

theorem UGraph.laplace_transpose (G : UGraph V E) : G.laplaceᵀ = G.laplace := by
  rw [← (G.orient_valid (fun _ => false)).laplace_eq,transpose_mul,transpose_transpose]

theorem UGraph.laplace_sum [Fintype V] (G : UGraph V E) (i : V) :
    ∑ j, G.laplace i j = 0 := by
  simp only [laplace,sub_apply,diagonal_apply,map_apply,sum_sub_distrib,
    sum_ite_eq,mem_univ,if_true,← Nat.cast_sum,G.adj_row,sub_self]

theorem DGraph.gram_entries (D : DGraph V E) (h : ∀ e, ¬D.Loop e) (i j : V) :
    (D.incidence * D.incidenceᵀ) i j =
      if i = j then (D.degree i : ℤ) else -(D.adjMatrix i j : ℤ) - D.adjMatrix j i := by
  simp only [← laplace_eq,UGraph.laplace,sub_apply,diagonal_apply,map_apply,underlying_degree,
    underlying_adjacency,Nat.cast_add]
  split
  · subst j
    have z : D.adjMatrix i i = 0 := Nat.eq_zero_of_not_pos fun p => by
      obtain ⟨e,m⟩ := (D.adj_pos _ _).mp p
      exact h e (by simp [Loop,tail,head,m])
    simp [z]
  omega

end Xu
