import Mathlib.Data.Set.Card
import XuGraph.Chapter01.Operations
import XuGraph.Chapter01.Extrema

open Finset
namespace Xu.DGraph

variable {V E : Type*} [Fintype E] (D : DGraph V E)

open scoped Classical in
noncomputable def outSize (S : Set V) : ℕ :=
  ∑ e, if D.Leaves S e then 1 else 0

open scoped Classical in
noncomputable def inSize (S : Set V) : ℕ :=
  ∑ e, if D.Enters S e then 1 else 0

theorem submodular_out (S T : Set V) :
    D.outSize (S ∩ T) + D.outSize (S ∪ T) ≤ D.outSize S + D.outSize T := by
  classical
  unfold outSize
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  by_cases a : D.tail e ∈ S <;> by_cases b : D.head e ∈ S <;>
    by_cases c : D.tail e ∈ T <;> by_cases d : D.head e ∈ T <;>
    simp [Leaves, a, b, c, d]

theorem reverse_out (S : Set V) : D.reverse.outSize S = D.inSize S := by
  classical
  unfold outSize inSize
  apply sum_congr rfl
  intro e _
  have h : D.reverse.Leaves S e ↔ D.Enters S e := and_comm
  simp only [h]

theorem submodular_in (S T : Set V) :
    D.inSize (S ∩ T) + D.inSize (S ∪ T) ≤ D.inSize S + D.inSize T := by
  simpa only [D.reverse_out] using D.reverse.submodular_out S T

variable [DecidableEq V]

theorem cut_balance (S : Finset V) :
    (∑ x ∈ S, D.outDegree x) + D.inSize S =
    (∑ x ∈ S, D.inDegree x) + D.outSize S := by
  classical
  unfold outDegree inDegree inSize outSize
  rw [sum_comm (s := S), sum_comm (s := S), ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases a : D.tail e ∈ S <;> by_cases b : D.head e ∈ S <;>
    simp [Enters, Leaves, a, b]

theorem balanced_iff [Fintype V] :
    D.Balanced ↔ ∀ S : Set V, S.Nonempty → D.outSize S = D.inSize S := by
  classical
  constructor
  · intro h S _
    have eq := D.cut_balance S.toFinset
    have ha : D.outDegree = D.inDegree := funext h
    rw [ha, Set.coe_toFinset] at eq
    exact (Nat.add_left_cancel eq).symm
  · intro h x
    have eq := D.cut_balance {x}
    simp only [sum_singleton, coe_singleton, h _ (Set.singleton_nonempty x)] at eq
    exact Nat.add_right_cancel eq

variable [Fintype V]

theorem out_neighbors_bound (h : D.Simple) (S : Set V) (hs : S.Nonempty) :
    D.minOut + 1 ≤ (S ∪ D.outNeighbors S).ncard := by
  classical
  obtain ⟨x,hx⟩ := hs
  let A := univ.filter fun e => D.tail e = x
  have inj : Set.InjOn D.head ↑A := by
    intro a ha b hb eq
    exact h.2 (Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) eq)
  have notin : x ∉ A.image D.head := by
    intro hn
    obtain ⟨e, he, ex⟩ := mem_image.mp hn
    exact h.1 e ((mem_filter.mp he).2.trans ex.symm)
  have sub : ↑(insert x (A.image D.head)) ⊆ S ∪ D.outNeighbors S := by
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact Or.inl hx
    obtain ⟨e, he, rfl⟩ := mem_image.mp hy
    by_cases hm : D.head e ∈ S
    · exact Or.inl hm
    exact Or.inr ⟨e, ⟨by rw [(mem_filter.mp he).2]; exact hx, hm⟩, rfl⟩
  have le := Set.ncard_le_ncard sub
  rw [Set.ncard_coe_finset, card_insert_of_notMem notin, card_image_of_injOn inj] at le
  have deg : #A = D.outDegree x := by simp [A, outDegree]
  rw [deg] at le
  exact (Nat.add_le_add_right (show D.minOut ≤ D.outDegree x from inf'_le _ (mem_univ _)) 1).trans le

theorem in_neighbors_bound (h : D.Simple) (S : Set V) (hs : S.Nonempty) :
    D.minIn + 1 ≤ (S ∪ D.inNeighbors S).ncard := by
  have simple : D.reverse.Simple := by
    refine ⟨fun e eq => h.1 e (Eq.symm eq), fun a b eq => h.2 ?_⟩
    exact Prod.swap_injective eq
  have eq : D.reverse.outNeighbors S = D.inNeighbors S := by
    have cut : D.reverse.outCut S = D.inCut S := by
      ext e
      exact and_comm
    rw [outNeighbors, cut]
    rfl
  rw [← eq]
  exact D.reverse.out_neighbors_bound simple S hs

end Xu.DGraph
