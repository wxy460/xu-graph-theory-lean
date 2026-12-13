import XuGraph.Chapter07.SwapCount
import Mathlib.Combinatorics.SimpleGraph.Circulant

namespace Xu
open Finset Equiv Equiv.Perm
open scoped Classical
noncomputable section

namespace Cayley
namespace Swaps
variable {V W : Type*} [DecidableEq V] [DecidableEq W]
  {S T : Finset (Perm V)} {x y z : V} {g h : Perm V} {n : ℕ}

open SimpleGraph

def bubbleSet (n : ℕ) := generators (pathGraph n)
def circleSet (n : ℕ) := generators (cycleGraph n)

theorem bubble_pair {i j : Fin n} :
    swap i j ∈ bubbleSet n ↔ i.val+1 = j.val ∨ j.val+1 = i.val := by
  rw [bubbleSet,original,pathGraph_adj]

theorem bubble_steps {p : Perm (Fin (n+1))} :
    p ∈ bubbleSet (n+1) ↔ ∃ i : Fin n, p = swap i.castSucc i.succ := by
  constructor
  · intro h
    obtain ⟨i,j,_,rfl⟩ := just _ _ h
    rcases bubble_pair.mp h with q|q
    · refine ⟨⟨i.val,by omega⟩,?_⟩
      exact congrArg₂ swap rfl (Fin.ext q.symm)
    · refine ⟨⟨j.val,by omega⟩,?_⟩
      exact (swap_comm i j).trans (congrArg₂ swap rfl (Fin.ext q.symm))
  rintro ⟨i,rfl⟩
  exact bubble_pair.mpr (Or.inl rfl)

theorem bubble_count (n : ℕ) : #(bubbleSet (n+1)) = n := by
  have t : #(univ : Finset (Fin n)) = n := by simp
  refine Eq.trans ?_ t
  symm
  refine card_bij (fun i _ => swap i.castSucc i.succ) ?_ ?_ ?_
  · exact fun i _ => bubble_steps.mpr ⟨i,rfl⟩
  · intro i _ j _ e
    rcases same_endpoints (show i.castSucc ≠ i.succ from fun h => by have := congrArg Fin.val h; simp at this) e with q|q
    · exact Fin.castSucc_injective _ q.1
    have a := congrArg Fin.val q.1
    have b := congrArg Fin.val q.2
    simp at a b
    omega
  intro p h
  obtain ⟨i,rfl⟩ := bubble_steps.mp h
  exact ⟨i,mem_univ _,rfl⟩

theorem circle_pair {i j : Fin (n+3)} :
    swap i j ∈ circleSet (n+3) ↔ swap i j ∈ bubbleSet (n+3) ∨
    (i.val = 0 ∧ j.val = n+2) ∨ (j.val = 0 ∧ i.val = n+2) := by
  rw [circleSet,original,bubble_pair,cycleGraph_adj']
  rcases lt_trichotomy i j with e|e|e
  · rw [Fin.coe_sub_iff_lt.mpr e, Fin.coe_sub_iff_le.mpr e.le]
    omega
  · subst j; rw [sub_self,Fin.val_zero]; omega
  rw [Fin.coe_sub_iff_le.mpr e.le, Fin.coe_sub_iff_lt.mpr e]
  omega

theorem circle_steps (n : ℕ) :
    circleSet (n+3) = insert (swap 0 (Fin.last (n+2))) (bubbleSet (n+3)) := by
  ext p
  rw [mem_insert]
  constructor
  · intro h
    obtain ⟨i,j,_,rfl⟩ := just _ _ h
    rcases circle_pair.mp h with u|⟨u,v⟩|⟨u,v⟩
    · exact .inr u
    · exact .inl (congrArg₂ swap (Fin.ext u) (Fin.ext v))
    exact .inl ((swap_comm _ _).trans (congrArg₂ swap (Fin.ext u) (Fin.ext v)))
  rintro (rfl|h)
  · exact circle_pair.mpr (.inr (.inl ⟨rfl,rfl⟩))
  obtain ⟨i,j,_,rfl⟩ := just _ _ h
  exact circle_pair.mpr (Or.inl h)

theorem circle_count (n : ℕ) : #(circleSet (n+3)) = n+3 := by
  have e : swap 0 (Fin.last (n+2)) ∉ bubbleSet (n+3) := by
    rw [bubble_pair,Fin.val_zero,Fin.val_last]
    omega
  rw [circle_steps,card_insert_of_notMem e,bubble_count]

end Swaps

end Cayley

end
end Xu
