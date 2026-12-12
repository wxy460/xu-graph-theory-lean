import XuGraph.Chapter01.MatrixBlocks
import XuGraph.Chapter01.MatrixWalks
import XuGraph.Chapter01.Topological

namespace Xu.DGraph
open Finset
variable {V E : Type*} (D : DGraph V E)

def NoLongCycle := ∀ n, 2 ≤ n → ¬Chain.CycleLength D.step n

theorem no_long_iff : D.NoLongCycle ↔
    ∀ x y, x ≠ y → D.Arc x y → ¬D.Reaches y x := by
  constructor
  · rintro h x y ne ⟨e,s⟩ r
    obtain ⟨p⟩ := Chain.of_reach (R := D.step) r
    obtain ⟨q,nd,_,_⟩ := p.erase_repetitions
    have pos : 1 ≤ q.length := Nat.pos_of_ne_zero (fun a => ne (q.zero_endpoints a).symm)
    exact h _ (Nat.succ_le_succ pos)
      ⟨x,.cons e s q,D.directed_cycle _ (Nat.succ_pos _) nd,rfl⟩
  rintro h n hn ⟨x,p,hp,rfl⟩
  cases p with
  | nil => exact (by decide : ¬2 ≤ (0:ℕ)) hn
  | @cons _ y _ e s p =>
    have ne := p.simple_endpoints hp.2.1 (Nat.le_of_succ_le_succ hn)
    exact h x y ne.symm ⟨e,s⟩ p.reach

variable [Fintype V]

def WeakOrder (label : V ≃ Fin D.order) := ∀ x y, D.Arc x y → label x ≤ label y

theorem weak_order_iff : (∃ label, D.WeakOrder label) ↔ D.NoLongCycle := by
  rw [no_long_iff]
  constructor
  · rintro ⟨f,k⟩ x y ne a r
    have opposite (u v) (h : D.Reaches u v) : f u ≤ f v := by
      induction h with
      | refl => exact le_rfl
      | tail _ s ih => exact ih.trans (k _ _ s)
    exact ne (f.injective (le_antisymm (k _ _ a) (opposite _ _ r)))
  intro h
  let e := (Fintype.equivFin V).symm
  let rank := fun i => #(D.ancestors (e i))
  let f := (Tuple.sort rank).trans e
  refine ⟨f.symm,fun x y a => ?_⟩
  by_cases eq : x = y
  · rw [eq]
  have lt := D.ancestor_lt (.single a) (h x y eq a)
  by_contra! gt
  have le : #(D.ancestors (f (f.symm y))) ≤ #(D.ancestors (f (f.symm x))) :=
    Tuple.monotone_sort rank gt.le
  rw [f.apply_symm_apply,f.apply_symm_apply] at le
  exact lt.not_ge le

variable [Fintype E] [DecidableEq V]

theorem adj_triangular :
    (∃ f : V ≃ Fin D.order, ∀ i j, j < i →
      (permMatrix ℕ f.symm * D.adjMatrix * permMatrix ℕ f) i j = 0) ↔ D.NoLongCycle := by
  rw [← D.weak_order_iff]
  apply exists_congr
  intro f
  simp only [perm_right,perm_left]
  constructor
  · intro h x y a
    by_contra! gt
    have z := h _ _ gt
    rw [f.symm_apply_apply,f.symm_apply_apply] at z
    exact ((D.adj_pos _ _).mpr a).ne' z
  intro h i j gt
  apply Nat.eq_zero_of_not_pos
  intro pos
  have le := h _ _ ((D.adj_pos _ _).mp pos)
  rw [f.apply_symm_apply,f.apply_symm_apply] at le
  exact gt.not_ge le

theorem positive_sum_iff (x y : V) :
    0 < (∑ i ∈ range D.order, D.adjMatrix ^ i) x y ↔ D.Reaches x y := by
  rw [Matrix.sum_apply]
  constructor
  · intro pos
    by_contra neg
    apply pos.ne'
    apply sum_eq_zero
    intro i _
    apply Nat.eq_zero_of_not_pos
    intro p
    obtain ⟨q,_⟩ := (D.pow_pos_iff _ _ _).mp p
    exact neg q.reach
  intro h
  obtain ⟨p⟩ := Chain.of_reach (R := D.step) h
  obtain ⟨q,nd,_,_⟩ := p.erase_repetitions
  have b := List.Nodup.length_le_card nd
  rw [Chain.length_vertices] at b
  exact sum_pos' (fun _ _ => Nat.zero_le _)
    ⟨q.length,mem_range.mpr b,(D.pow_pos_iff _ _ _).mpr ⟨q,rfl⟩⟩

theorem strong_iff_power_sum_positive : D.Strong ↔
    ∀ x y, 0 < (∑ i ∈ range D.order, D.adjMatrix ^ i) x y :=
  forall_congr' fun x => forall_congr' fun y => (D.positive_sum_iff x y).symm

end Xu.DGraph
