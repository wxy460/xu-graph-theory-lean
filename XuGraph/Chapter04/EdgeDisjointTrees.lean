import XuGraph.Chapter04.TreePartition
import XuGraph.Chapter04.StrongOrientation

namespace Xu.UGraph
open Finset
open scoped Classical
variable {V E : Type*} (G : UGraph V E) [Fintype E] {n k : ℕ}

theorem part_cuts (p : V → Fin n) :
    ∑ i, (G.cutFin {v | p v = i}).card = 2 * (G.acrossParts p univ).card := by
  simp_rw [G.cut_card]
  rw [sum_comm,acrossParts,card_filter,mul_sum]
  apply sum_congr rfl
  intro e _
  obtain ⟨⟨x,y⟩,a⟩ := Sym2.mk_surjective (G.ends e)
  have q : G.ends e = s(x,y) := a.symm
  by_cases h : p x = p y
  · simp [G.sides q,q,mono,h]
  have eq (i) : (if e ∈ G.cut {v | p v = i} then 1 else 0) =
      (if p x = i then 1 else 0) + (if p y = i then 1 else 0) := by
    by_cases l : p x = i
    · subst i
      simp [G.sides q,Ne.symm h]
    simp [G.sides q,l]
  simp_rw [eq]
  simp [sum_add_distrib,q,mono,h]

theorem partition_surplus (h : G.KEdgeConnected (2*k)) (p : V → Fin n)
    (s : Function.Surjective p) (u : 2 ≤ n) :
    k * n ≤ (G.acrossParts p univ).card := by
  haveI : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using u)
  have d : ∑ _ : Fin n, 2*k ≤ ∑ i, (G.cutFin {v | p v = i}).card := by
    apply sum_le_sum
    intro i _
    obtain ⟨j,a⟩ := exists_ne i
    obtain ⟨x,c⟩ := s i
    obtain ⟨y,b⟩ := s j
    exact le_trans h (G.edge_le ⟨x,c⟩ ⟨y,show ¬p y = i from b ▸ a⟩)
  rw [G.part_cuts,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm n,
    mul_assoc] at d
  omega

theorem partition_of_lambda (h : G.KEdgeConnected (2*k)) : G.TreePartitionBound k := by
  intro n p s
  by_cases l : 2 ≤ n
  · exact (Nat.mul_le_mul_left k (Nat.sub_le n 1)).trans (G.partition_surplus h p s l)
  simp [show n-1 = 0 by omega]

theorem edge_disjoint_trees [Fintype V] (h : G.KEdgeConnected (2*k)) :
    ∃ T : Fin k → Finset E, (∀ i, G.SpanningTree (T i)) ∧
      ∀ i j, i ≠ j → Disjoint (T i) (T j) :=
  (G.tutte_nash_williams k).mpr (G.partition_of_lambda h)

end Xu.UGraph
