import Mathlib.Data.Fintype.BigOperators
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring

namespace Xu
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def Meeting : Prop :=
  ∀ x y, x ≠ y → #(G.neighborFinset x ∩ G.neighborFinset y) = if G.Adj x y then 0 else 2

namespace Meeting

variable {G} (h : Meeting G)
include h

theorem two {u y x : V} (a : G.Adj u x) (b : G.Adj y x) (ne : u ≠ y) :
    ∃! v, G.Adj u v ∧ G.Adj y v ∧ v ≠ x := by
  let common := G.neighborFinset u ∩ G.neighborFinset y
  have mem : x ∈ common := by simp [common, a, b]
  have card : #common = 2 := by
    have eq : #common = if G.Adj u y then 0 else 2 := h _ _ ne
    have pos := card_pos.mpr ⟨x, mem⟩
    split at eq <;> omega
  have one : #(common.erase x) = 1 := by rw [card_erase_of_mem mem, card]
  obtain ⟨v, hv⟩ := card_eq_one.mp one
  have char (z : V) : (G.Adj u z ∧ G.Adj y z ∧ z ≠ x) ↔ z = v := by
    rw [← mem_singleton, ← hv]
    simp [common, and_comm, and_left_comm]
  exact ⟨v, (char v).mpr rfl, fun z => (char z).mp⟩

theorem degree_le {x y : V} (xy : G.Adj x y) : G.degree x ≤ G.degree y := by
  have pair (u : V) (hu : u ∈ (G.neighborFinset x).erase y) :
      ∃ v, v ∈ (G.neighborFinset y).erase x ∧ G.Adj u v := by
    obtain ⟨uy, ux⟩ := mem_erase.mp hu
    obtain ⟨v, ⟨uv, yv, vx⟩, _⟩ := h.two ((G.mem_neighborFinset _ _).mp ux).symm xy.symm uy
    exact ⟨v, mem_erase.mpr ⟨vx, (G.mem_neighborFinset _ _).mpr yv⟩, uv⟩
  letI : Nonempty V := ⟨x⟩
  choose! f hf using pair
  have le : #((G.neighborFinset x).erase y) ≤ #((G.neighborFinset y).erase x) := by
    refine card_le_card_of_injOn f (fun u hu => (hf u hu).1) ?_
    intro u hu w hw eq
    obtain ⟨vx, yv⟩ := mem_erase.mp (hf u hu).1
    obtain ⟨uy, xu⟩ := mem_erase.mp hu
    obtain ⟨wy, xw⟩ := mem_erase.mp hw
    obtain ⟨z, _, unique⟩ := h.two ((G.mem_neighborFinset _ _).mp yv).symm xy vx
    have vw : G.Adj (f u) w := eq.symm ▸ (hf w hw).2.symm
    exact (unique u ⟨(hf u hu).2.symm, (G.mem_neighborFinset _ _).mp xu, uy⟩).trans
      (unique w ⟨vw, (G.mem_neighborFinset _ _).mp xw, wy⟩).symm
  have hx := (G.mem_neighborFinset _ _).mpr xy
  have hy := (G.mem_neighborFinset _ _).mpr xy.symm
  rw [← G.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  rw [card_erase_of_mem hx, card_erase_of_mem hy] at le
  have := card_pos.mpr ⟨x, hy⟩
  omega

theorem regular (x y : V) : G.degree x = G.degree y := by
  have same {u v : V} (e : G.Adj u v) : G.degree u = G.degree v :=
    le_antisymm (h.degree_le e) (h.degree_le e.symm)
  by_cases eq : x = y
  · rw [eq]
  by_cases e : G.Adj x y
  · exact same e
  have cnt := h x y eq
  rw [if_neg e] at cnt
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < #(G.neighborFinset x ∩ G.neighborFinset y) by omega)
  simp only [mem_inter, SimpleGraph.mem_neighborFinset] at hz
  exact (same hz.1).trans (same hz.2).symm

theorem order [Nonempty V] {k : ℕ} (reg : ∀ x, G.degree x = k) :
    Fintype.card V = (k * k + k + 2) / 2 := by
  obtain ⟨x⟩ := ‹Nonempty V›
  let N := G.neighborFinset
  have deg (y : V) : #(N y) = k := by simp [N, reg]
  have double : ∑ y, #(N x ∩ N y) = k * k := by
    have pair (y : V) : #(N x ∩ N y) = ∑ z ∈ N x, if y ∈ N z then 1 else 0 := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      apply congrArg Finset.card
      ext z
      simp only [mem_inter, mem_filter, N, SimpleGraph.mem_neighborFinset]
      exact and_congr_right fun _ => ⟨fun a => a.symm, fun a => a.symm⟩
    simp_rw [pair]
    rw [sum_comm]
    simp [deg]
  have each (y : V) :
      #(N x ∩ N y) + (if y ∈ N x then 2 else 0) + (if y = x then 2 else 0) =
        2 + (if y = x then k else 0) := by
    by_cases e : y = x
    · subst y; simp [N, reg, add_comm]
    have eq := h x y (Ne.symm e)
    by_cases a : G.Adj x y <;> simp [N, eq, e, a]
  have total := sum_congr (s₁ := univ) rfl (fun y _ => each y)
  have neighbors : (∑ y, if y ∈ N x then 2 else 0) = k * 2 := by
    rw [← sum_filter, sum_const, filter_mem_eq_inter, univ_inter, deg, smul_eq_mul]
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, double, neighbors] at total
  simp at total
  omega

end Meeting
end Xu
