import XuGraph.Chapter01.Relations
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

open Finset
namespace Xu

structure Network (V E : Type*) where
  graph : DGraph V E
  connected : graph.Connected
  source : V
  sink : V
  distinct : source ≠ sink
  weight : E → ℝ

structure CapacityNetwork (V E : Type*) extends Network V E where
  nonneg : ∀ a, 0 ≤ weight a

namespace CapacityNetwork

variable {V E : Type*} (N : CapacityNetwork V E)

def Integral := ∀ a, ∃ n : ℕ, N.weight a = ↑n

structure Cut where
  side : Set V
  start : N.source ∈ side
  stop : N.sink ∉ side

variable [Fintype E]

open scoped Classical in
noncomputable def capacity (C : N.Cut) : ℝ :=
  ∑ a, if N.graph.Leaves C.side a then N.weight a else 0

def Minimum (C : N.Cut) := ∀ B, N.capacity C ≤ N.capacity B

variable [DecidableEq V]

noncomputable def net (f : E → ℝ) (x : V) : ℝ :=
  ∑ a, ((if N.graph.tail a = x then f a else 0) -
        (if N.graph.head a = x then f a else 0))

def Flow (f : E → ℝ) :=
  (∀ a, 0 ≤ f a ∧ f a ≤ N.weight a) ∧
  ∀ x, x ≠ N.source → x ≠ N.sink → N.net f x = 0

noncomputable def value (f : E → ℝ) := N.net f N.source

def Maximum (f : E → ℝ) := N.Flow f ∧ ∀ g, N.Flow g → N.value g ≤ N.value f

def MaxFlowMinCut : Prop := ∃ f C, N.Maximum f ∧ N.Minimum C ∧ N.value f = N.capacity C

variable [Fintype V]

theorem balance (f : E → ℝ) (hf : N.Flow f) : N.value f = -N.net f N.sink := by
  have zero : ∑ x, N.net f x = 0 := by
    unfold net
    rw [sum_comm]
    simp [sum_sub_distrib]
  have split (x : V) : N.net f x =
      (if N.source = x then N.value f else 0) + (if N.sink = x then N.net f N.sink else 0) := by
    by_cases h : x = N.source
    · subst x; simp [value, N.distinct.symm]
    by_cases k : x = N.sink
    · subst x; simp [N.distinct]
    simp [hf.2 x h k, Ne.symm h, Ne.symm k]
  rw [sum_congr rfl (fun x _ => split x), sum_add_distrib] at zero
  simpa using eq_neg_of_add_eq_zero_left zero

theorem weak_duality (f : E → ℝ) (hf : N.Flow f) (C : N.Cut) :
    N.value f ≤ N.capacity C := by
  classical
  have su : (∑ x ∈ C.side.toFinset, N.net f x) = N.value f := by
    apply sum_eq_single_of_mem N.source (Set.mem_toFinset.mpr C.start)
    intro x hx h
    exact hf.2 x h (fun eq => C.stop (eq ▸ Set.mem_toFinset.mp hx))
  rw [← su, capacity]
  unfold net
  rw [sum_comm]
  refine sum_le_sum fun a _ => ?_
  rw [sum_sub_distrib]
  have ha := hf.1 a
  by_cases h : N.graph.tail a ∈ C.side <;> by_cases k : N.graph.head a ∈ C.side <;>
    simp [DGraph.Leaves, h, k, ha.1, ha.2]

theorem optimal_of_equal (f : E → ℝ) (hf : N.Flow f) (C : N.Cut)
    (eq : N.value f = N.capacity C) : N.Maximum f ∧ N.Minimum C := by
  exact ⟨⟨hf, fun g hg => (N.weak_duality g hg C).trans_eq eq.symm⟩,
    fun B => eq.symm.trans_le (N.weak_duality f hf B)⟩

end CapacityNetwork
end Xu
