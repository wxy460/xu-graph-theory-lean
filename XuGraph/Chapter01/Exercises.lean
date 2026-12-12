import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring

namespace Xu
open Finset

variable {V : Type*} [Fintype V]

theorem large_neighborhood (R : V → V → Prop) (refl : ∀ x, R x x)
    (three : ∀ x y z, x ≠ y → x ≠ z → y ≠ z → R x y ∨ R x z ∨ R y z)
    (n : ℕ) (size : Fintype.card V = 2 * n + 1) :
    ∃ x : V, ∃ S : Finset V, n + 1 ≤ #S ∧ ∀ y ∈ S, R x y := by
  classical
  by_cases all : ∀ x y, R x y
  · have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨x⟩ := this
    exact ⟨x, univ, by rw [card_univ]; omega, fun y _ => all x y⟩
  push Not at all
  obtain ⟨x, y, bad⟩ := all
  let B (u : V) := univ.filter (R u)
  have cover : univ ⊆ B x ∪ B y := by
    intro z _
    simp only [B, mem_union, mem_filter, mem_univ, true_and]
    by_cases a : x = z
    · exact Or.inl (a ▸ refl x)
    by_cases b : y = z
    · exact Or.inr (b ▸ refl y)
    exact (three x y z (fun eq => bad (eq ▸ refl x)) a b).resolve_left bad
  have h := (card_le_card cover).trans (card_union_le _ _)
  rw [card_univ, size] at h
  by_cases hx : n + 1 ≤ #(B x)
  · exact ⟨x, B x, hx, fun _ h => (mem_filter.mp h).2⟩
  · exact ⟨y, B y, by omega, fun _ h => (mem_filter.mp h).2⟩

def near (x y : ℝ × ℝ) := (x.1 - y.1)^2 + (x.2 - y.2)^2 < 1

theorem unit_disk {n : ℕ} (p : Fin (2 * n + 1) → ℝ × ℝ)
    (h : ∀ x y z, x ≠ y → x ≠ z → y ≠ z →
      near (p x) (p y) ∨ near (p x) (p z) ∨ near (p y) (p z)) :
    ∃ c : ℝ × ℝ, ∃ S : Finset (Fin (2 * n + 1)), n + 1 ≤ #S ∧ ∀ y ∈ S, near c (p y) := by
  obtain ⟨x, hs⟩ := large_neighborhood (fun x y => near (p x) (p y))
    (by intro x; simp [near]) h n (Fintype.card_fin _)
  exact ⟨p x, hs⟩

theorem languages {L : Type*} (speaks : Fin 9 → Finset L)
    (few : ∀ x, #(speaks x) ≤ 3)
    (three : ∀ x y z, x ≠ y → x ≠ z → y ≠ z →
      (∃ a ∈ speaks x, a ∈ speaks y) ∨ (∃ a ∈ speaks x, a ∈ speaks z) ∨
      (∃ a ∈ speaks y, a ∈ speaks z)) :
    ∃ a : L, ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ a ∈ speaks x ∧ a ∈ speaks y ∧ a ∈ speaks z := by
  classical
  let R (x y : Fin 9) := x = y ∨ ∃ a ∈ speaks x, a ∈ speaks y
  have hh : ∀ x y z, x ≠ y → x ≠ z → y ≠ z → R x y ∨ R x z ∨ R y z := by
    intro x y z a b c
    rcases three x y z a b c with h | h | h
    · exact .inl (.inr h)
    · exact .inr (.inl (.inr h))
    · exact .inr (.inr (.inr h))
  obtain ⟨x, S, big, good⟩ := large_neighborhood R (fun _ => .inl rfl) hh 4 (by decide)
  let others (a : L) := S.filter (fun y => y ≠ x ∧ a ∈ speaks y)
  have cover : S.erase x ⊆ (speaks x).biUnion others := by
    intro y hy
    obtain ⟨ne, mem⟩ := mem_erase.mp hy
    obtain ⟨a, ax, ay⟩ := (good y mem).resolve_left ne.symm
    exact mem_biUnion.mpr ⟨a, ax, mem_filter.mpr ⟨mem, ne, ay⟩⟩
  have crowded : ∃ a ∈ speaks x, 1 < #(others a) := by
    by_contra! bad
    have bound := (card_le_card cover).trans (card_biUnion_le.trans (sum_le_sum bad))
    simp only [sum_const, smul_eq_mul, mul_one] at bound
    have := few x
    by_cases hx : x ∈ S
    · rw [card_erase_of_mem hx] at bound
      omega
    rw [erase_eq_of_notMem hx] at bound
    omega
  obtain ⟨a, ax, card⟩ := crowded
  obtain ⟨y, hy, z, hz, ne⟩ := one_lt_card.mp card
  obtain ⟨_, yx, ay⟩ := mem_filter.mp hy
  obtain ⟨_, zx, az⟩ := mem_filter.mp hz
  exact ⟨a, x, y, z, yx.symm, zx.symm, ne, ax, ay, az⟩

end Xu
