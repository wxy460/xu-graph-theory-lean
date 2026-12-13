import XuGraph.Chapter04.TileScales
import XuGraph.Chapter04.SpragueData
import Mathlib.Tactic.FieldSimp

namespace Xu.Sprague
open Tiling
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

def first := (List.finRange 14).map (fun i => (SeedA.pieces i).s)
def second := (List.finRange 16).map (fun i => (SeedB.pieces i).s)
def left := (List.finRange 22).map (fun i => 23 * (SeedC.pieces i).s)
def right := (List.finRange 24).map (fun i => 14 * (SeedD.pieces i).s)
def start := first ++ second
def sizes := left ++ right

theorem seeds : (∀ i ∈ first, i ∉ second) ∧ (∀ i ∈ left, i ∉ right) ∧
    (∀ i ∈ start, 0 < i ∧ i ≤ 300) ∧ (∀ i ∈ sizes, 28 ≤ i ∧ i ≤ 1456) := by
  decide +kernel

theorem start_checks : ∀ t ∈ start, ∀ u ∈ sizes, ∀ d : Fin 8,
    t * 3542 ≠ u * W d := by decide +kernel

theorem scale_checks : ∀ t ∈ sizes, ∀ u ∈ sizes, ∀ d : Fin 8,
    t * 820 < u * W (d.val+1) ∨ u * W (d.val+2) < t * 1324 := by decide +kernel

variable {t u : ℕ}

theorem no_initial_collision (a : t ∈ start) (b : u ∈ sizes) (k : ℕ) :
    t * 3542 ≠ u * W k := by
  by_cases c : k < 8
  · exact start_checks _ a _ b ⟨k,c⟩
  have m := Nat.mul_le_mul (seeds.2.2.2 _ b).1 (growth.monotone (show 8 ≤ k by omega))
  have v := (seeds.2.2.1 _ a).2
  rw [show W 8 = 38464 from rfl] at m
  omega

theorem no_collision (a : t ∈ sizes) (b : u ∈ sizes) {j k : ℕ} (lt : j < k) :
    t * W j ≠ u * W k := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show j ≤ k from lt.le)
  obtain ⟨lo,hi⟩ := bounds j d
  have sep : t * 820 < u * W d ∨ u * W (d+1) < t * 1324 := by
    by_cases c : d < 9
    · cases d with
      | zero => omega
      | succ d => exact scale_checks _ a _ b ⟨d,by omega⟩
    have m := Nat.mul_le_mul (seeds.2.2.2 _ b).1 (growth.monotone (show 9 ≤ d by omega))
    rw [show W 9 = 62236 from rfl] at m
    have v := (seeds.2.2.2 _ a).2
    left;omega
  intro eq
  rcases sep with s|s
  · have h := Nat.mul_lt_mul_of_pos_right s (W_pos j)
    have e := Nat.mul_le_mul_left u lo
    rw [← mul_assoc,← mul_assoc] at e
    rw [mul_right_comm t,eq] at h
    exact h.not_ge e
  have h := Nat.mul_lt_mul_of_pos_right s (W_pos j)
  have e := Nat.mul_le_mul_left u hi
  rw [← mul_assoc,← mul_assoc] at e
  rw [mul_right_comm t,eq] at h
  exact h.not_ge e

end Xu.Sprague
