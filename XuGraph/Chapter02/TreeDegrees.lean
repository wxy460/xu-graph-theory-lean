import XuGraph.Chapter02.ForestExamples
import XuGraph.Chapter01.BipartiteCriterion
import XuGraph.Chapter01.Rotation

namespace Xu.UGraph
open Finset
variable {V E : Type*} (G : UGraph V E)

theorem tree_bipartite [Nontrivial V] (h : G.Tree) : G.Bipartite := by
  refine G.bipartite_iff_no_odd.mpr ⟨inferInstance,?_⟩
  rintro ⟨x,p,t,_⟩
  exact h.2 ⟨_,x,p,t,rfl⟩

variable [Fintype V] [Fintype E] [DecidableEq V]

def degreeClass (i : ℕ) : Finset V := univ.filter (fun x => G.degree x = i)

theorem tree_degree_positive [Nontrivial V] (h : G.Tree) (x : V) : 0 < G.degree x := by
  classical
  obtain ⟨y,n⟩ := exists_ne x
  obtain ⟨e,u,rfl',v,_,s⟩ := G.connected_iff_cut.mp h.1 {x}
    (Set.singleton_nonempty _) ⟨y,n⟩
  obtain rfl : u = x := rfl'
  rw [← G.lastSet_card (G.forest_simple h.2),card_pos]
  exact ⟨v,mem_filter.mpr ⟨mem_univ _,e,s⟩⟩

theorem leaf_formula [Nontrivial V] (h : G.Tree) :
    (G.degreeClass 1).card = 2 + ∑ v with 3 ≤ G.degree v, (G.degree v - 2) := by
  have step (v : V) : G.degree v + (if G.degree v = 1 then 1 else 0) =
      2 + (if 3 ≤ G.degree v then G.degree v - 2 else 0) := by
    have pos := G.tree_degree_positive h v
    split <;> split <;> omega
  have eq := sum_congr (s₁ := univ) rfl (fun v _ => step v)
  rw [sum_add_distrib,sum_add_distrib,G.handshaking,sum_const,card_univ,smul_eq_mul,
    ← sum_filter,← sum_filter,sum_const,smul_eq_mul,mul_one] at eq
  have count := (G.tree_size.mp h).2
  unfold order at count
  unfold degreeClass
  omega

theorem degree_le_leaves [Nontrivial V] (h : G.Tree) (v : V) :
    G.degree v ≤ (G.degreeClass 1).card := by
  rw [G.leaf_formula h]
  by_cases m : 3 ≤ G.degree v
  · have le := single_le_sum (f := fun x => G.degree x - 2) (fun x _ => Nat.zero_le _)
      (show v ∈ univ.filter (fun x => 3 ≤ G.degree x) from mem_filter.mpr ⟨mem_univ v,m⟩)
    dsimp only at le
    omega
  omega

theorem max_degree_le_leaves [Nontrivial V] (h : G.Tree) :
    G.maxDegree ≤ (G.degreeClass 1).card :=
  sup'_le (Finset.univ_nonempty_iff.mpr G.vertices) G.degree fun v _ => G.degree_le_leaves h v

theorem fewer_high_degree [Nontrivial V] (h : G.Tree) (i : ℕ) (hi : 3 ≤ i) :
    (G.degreeClass i).card + 2 ≤ (G.degreeClass 1).card := by
  rw [G.leaf_formula h,add_comm 2]
  apply Nat.add_le_add_right
  have sub : G.degreeClass i ⊆ univ.filter (fun v => 3 ≤ G.degree v) := by
    intro v m
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2.symm ▸ hi⟩
  have le : ∑ _v ∈ G.degreeClass i, 1 ≤ ∑ v ∈ G.degreeClass i, (G.degree v - 2) := by
    apply sum_le_sum
    intro v m
    rw [(mem_filter.mp m).2]
    omega
  rw [sum_const,smul_eq_mul,mul_one] at le
  exact le.trans (sum_le_sum_of_subset sub)

theorem degree_alternatives [Nontrivial V] (h : G.Tree) :
    (∀ i, 2 ≤ i → i ≤ G.maxDegree → (G.degreeClass i).card ≤ (G.degreeClass 1).card) ∨
    ((G.degreeClass 1).card < (G.degreeClass 2).card ∧
      ∀ i, 3 ≤ i → i ≤ G.maxDegree → (G.degreeClass i).card < (G.degreeClass 1).card) := by
  by_cases le : (G.degreeClass 2).card ≤ (G.degreeClass 1).card
  · left
    intro i hi _
    by_cases eq : i = 2
    · exact eq.symm ▸ le
    have := G.fewer_high_degree h i (by omega)
    omega
  right
  refine ⟨lt_of_not_ge le,fun i hi _ => ?_⟩
  have := G.fewer_high_degree h i hi
  omega

theorem part_leaves (h : G.Tree) (p : V → Bool) (a : G.Bipartition p) (b : Bool) :
    #{x | p x = b} + 1 ≤ #{x | p x ≠ b} + #{x | p x = b ∧ G.degree x = 1} := by
  haveI := G.parts_nontrivial ⟨p,a⟩
  let X := univ.filter fun x => p x = b
  have le : ∑ _x ∈ X, 2 ≤ ∑ x ∈ X, (G.degree x + (if G.degree x = 1 then 1 else 0)) := by
    apply sum_le_sum
    intro x _
    have := G.tree_degree_positive h x
    split <;> omega
  unfold X at le
  rw [sum_const,smul_eq_mul,sum_add_distrib,G.part_degree p a b,← sum_filter,filter_filter,
    sum_const,smul_eq_mul,mul_one] at le
  have n := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun x => p x = b)
  rw [card_univ] at n
  change #{x | p x = b} + #{x | p x ≠ b} = Fintype.card V at n
  have eq := (G.tree_size.mp h).2
  unfold order at eq
  omega

theorem large_part_leaf (h : G.Tree) (p : V → Bool) (a : G.Bipartition p) (b : Bool)
    (le : #{x | p x ≠ b} ≤ #{x | p x = b}) : ∃ x, p x = b ∧ G.degree x = 1 := by
  have := G.part_leaves h p a b
  obtain ⟨x,m⟩ := card_pos.mp (show 0 < #{x | p x = b ∧ G.degree x = 1} by omega)
  exact ⟨x,(mem_filter.mp m).2⟩

end Xu.UGraph
