import XuGraph.Chapter04.FanEndpoints
import XuGraph.Chapter04.SeparatedSides
import XuGraph.Chapter01.MinimumCycles
import Mathlib.Algebra.Order.Floor.Div

namespace Xu
open Finset
open scoped Classical
variable {V E : Type*} {x : V} {Y : Finset V} {k : ℕ}

theorem Chain.Fan.branch_sum [Fintype V] {G : UGraph V E} (F : Chain.Fan G.step x Y k) :
    (∑ i, (F.branch i).length) + 1 ≤ Fintype.card V := by
  have t := F.points.toFinset.card_le_univ
  rw [List.toFinset_card_of_nodup F.points_nodup,← F.link_count,links,List.length_flatMap,
    ← List.sum_toFinset _ (nodup_toList _),toList_toFinset] at t
  exact t

namespace DGraph
variable (D : DGraph V E) [Fintype V]

noncomputable def strictPredecessors (x : V) := univ.filter fun y => y ≠ x ∧ D.Arc y x

theorem many_predecessors (x : V) :
    D.vertexConnectivity ≤ (D.strictPredecessors x).card := by
  let T := D.strictPredecessors x
  have a : x ∉ T := by simp [T,strictPredecessors]
  let A := (insert x T)ᶜ
  by_cases w : A.Nonempty
  · have g : Chain.Gap D.step A {x} := by
      refine ⟨w,singleton_nonempty _,disjoint_left.mpr ?_,?_⟩
      · simp [A];tauto
      intro u i y j m
      obtain rfl := mem_singleton.mp j
      simp only [A,mem_compl,mem_insert,not_or] at i
      exact i.2 (mem_filter.mpr ⟨mem_univ _,i.1,m⟩)
    have b := g.bound
    have c := card_le_univ (insert x T)
    rw [card_insert_of_notMem a] at c
    unfold A at b
    rw [card_compl,card_insert_of_notMem a,card_singleton] at b
    change Chain.connectivity D.step ≤ T.card
    omega
  have z : A.card = 0 := Nat.eq_zero_of_not_pos (mt card_pos.mp w)
  change ((insert x T)ᶜ).card = 0 at z
  rw [card_compl,card_insert_of_notMem a] at z
  apply (Chain.connectivity_bound D.step).trans
  change _ ≤ T.card
  omega

variable [Fintype E]

theorem cycle_through (h : D.KConnected k) (pos : 0 < k) (x : V) :
    ∃ p : D.DirectedWalk x x, p.IsCycle ∧ p.length ≤ D.order ⌈/⌉ k := by
  have t : k ≤ (D.strictPredecessors x).card := le_trans h (D.many_predecessors x)
  have f := D.fan_lemma h (show x ∉ D.strictPredecessors x by simp [strictPredecessors])
  rw [min_eq_right t] at f
  obtain ⟨F⟩ := f
  obtain ⟨B,_,_,a⟩ := D.fan_tree F
  have w : ∃ i, (F.branch i).length < D.order ⌈/⌉ k := by
    by_contra! r
    have l : (∑ _ : Fin k, D.order ⌈/⌉ k) ≤ ∑ i, (B.branch i).length := by
      apply sum_le_sum
      intro i _
      rw [Chain.length,(a i).2]
      exact r i
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at l
    have y : D.order ≤ k * (D.order ⌈/⌉ k) := (ceilDiv_le_iff_le_mul pos).mp le_rfl
    have g := B.branch_sum
    unfold order at y l
    omega
  obtain ⟨i,m⟩ := w
  obtain ⟨e,l⟩ := (mem_filter.mp (F.ends i)).2.2
  let p := (F.branch i).append (.cons e l (.nil x))
  have n : p.length = (F.branch i).length + 1 := (F.branch i).append_length _
  refine ⟨p,D.directed_cycle p (by omega) ?_,by omega⟩
  have d := (F.branch i).simple_tail (F.simple i)
  simp only [p,Chain.tail_append,Chain.vertices,List.tail_cons,List.nodup_append']
  exact ⟨d.2,by simp,by simpa using d.1⟩

theorem girth_by_connectivity (h : D.KConnected k) (pos : 0 < k) :
    Chain.girth D.step ≤ (D.order ⌈/⌉ k : ℕ) := by
  obtain ⟨v⟩ := D.vertices
  obtain ⟨p,a,b⟩ := D.cycle_through h pos v
  exact (Chain.girth_le ⟨v,p,a,rfl⟩).trans (ENat.coe_le_coe.mpr b)

end DGraph
end Xu
