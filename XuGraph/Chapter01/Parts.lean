import Mathlib.Algebra.BigOperators.Fin
import XuGraph.Chapter01.Counting
import XuGraph.Chapter01.Degrees
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Tactic.Linarith

namespace Xu
open SimpleGraph Finset Fintype
variable {V E : Type*} {k : ℕ}

def UGraph.Triangle [Fintype V] (G : UGraph V E) := G.Complete ∧ G.order = 3

def UGraph.EquallyBipartite (G : UGraph V E) : Prop :=
  ∃ p, G.Bipartition p ∧ Nonempty ({x // p x = false} ≃ {x // p x = true})

def UGraph.RegularBipartite [Fintype E] [DecidableEq V] (G : UGraph V E) (k : ℕ) :=
  G.EquallyBipartite ∧ G.Regular k

def Partite (G : SimpleGraph V) (p : V → Fin k) :=
  Function.Surjective p ∧ ∀ ⦃x y⦄, G.Adj x y → p x ≠ p y

def CompleteParts (G : SimpleGraph V) (p : V → Fin k) :=
  Function.Surjective p ∧ ∀ x y, G.Adj x y ↔ p x ≠ p y

def partSize [Fintype V] (p : V → Fin k) (i : Fin k) := #{v | p v = i}

def EqualParts [Fintype V] (G : SimpleGraph V) (p : V → Fin k) (n : ℕ) :=
  CompleteParts G p ∧ ∀ i, partSize p i = n

def CompleteTwo (G : SimpleGraph V) := ∃ p : V → Fin 2, CompleteParts G p

def Star [Fintype V] (G : SimpleGraph V) :=
  ∃ p : V → Fin 2, CompleteParts G p ∧ partSize p 0 = 1

def turan (n k : ℕ) : SimpleGraph (Fin n) where
  Adj x y := x.val % k ≠ y.val % k

theorem turan_eq (n k : ℕ) : turan n k = turanGraph n k := rfl

section
variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {p : V → Fin k}

theorem part_sum (p : V → Fin k) : ∑ i, partSize p i = card V := by
  simp [partSize, sum_card_fiberwise_eq_card_filter]

theorem part_degrees (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → Fin k) :
    2 * #G.edgeFinset = ∑ i, ∑ x with p x = i, G.degree x := by
  rw [Finset.sum_fiberwise, sum_degrees_eq_twice_card_edges]

theorem part_bound (h : Partite G p) :
    2 * #G.edgeFinset ≤ ∑ i, partSize p i * (card V - partSize p i) := by
  classical
  rw [part_degrees G p]
  refine sum_le_sum fun i _ => ?_
  calc
    _ ≤ ∑ _x : V with p _x = i, (card V - partSize p i) := by
      refine sum_le_sum fun x hx => ?_
      have hs : G.neighborFinset x ⊆ univ \ univ.filter (fun y => p y = i) := by
        intro y hy
        refine mem_sdiff.mpr ⟨mem_univ _, fun eq => h.2 ((G.mem_neighborFinset _ _).mp hy) ?_⟩
        exact (mem_filter.mp hx).2.trans (mem_filter.mp eq).2.symm
      simpa [card_sdiff_of_subset (subset_univ _), partSize] using card_le_card hs
    _ = _ := by rw [sum_const, smul_eq_mul]; rfl

theorem complete_parts_count (h : CompleteParts G p) :
    2 * #G.edgeFinset = ∑ i, partSize p i * (card V - partSize p i) := by
  classical
  rw [part_degrees G p]
  refine sum_congr rfl fun i _ => ?_
  have deg (x : V) (hx : x ∈ univ.filter (fun v => p v = i)) : G.degree x = card V - partSize p i := by
    have e : G.neighborFinset x = univ \ univ.filter (fun y => p y = i) := by
      ext y
      simp [h.2, (mem_filter.mp hx).2, ne_comm]
    rw [← card_neighborFinset_eq_degree, e, card_sdiff_of_subset (subset_univ _), card_univ]
    rfl
  rw [sum_congr rfl deg, sum_const, smul_eq_mul]
  rfl

theorem equal_parts_count {n : ℕ} (h : EqualParts G p n) :
    2 * #G.edgeFinset = k * (k - 1) * n ^ 2 := by
  have count := part_sum p
  simp [h.2] at count
  rw [complete_parts_count h.1, ← count]
  simp only [h.2, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  rw [show k * n - n = (k - 1) * n by rw [Nat.sub_mul, one_mul]]
  ring

theorem two_part_counts (p : V → Fin 2) :
    partSize p 0 + partSize p 1 = card V := by
  simpa [Fin.sum_univ_two] using part_sum p

theorem two_parts_formula (p : V → Fin 2) :
    (∑ i, partSize p i * (card V - partSize p i)) = 2 * (partSize p 0 * partSize p 1) := by
  rw [Fin.sum_univ_two, ← two_part_counts p]
  rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel]
  ring

theorem complete_two_count {p : V → Fin 2} (h : CompleteParts G p) :
    #G.edgeFinset = partSize p 0 * partSize p 1 := by
  have eq := complete_parts_count h
  rw [two_parts_formula] at eq
  omega

theorem two_part_bound {p : V → Fin 2} (h : Partite G p) :
    4 * #G.edgeFinset ≤ card V ^ 2 ∧
    (Odd (card V) → 4 * #G.edgeFinset ≤ card V ^ 2 - 1) := by
  have e := part_bound h
  rw [two_parts_formula] at e
  have hq : 4 * #G.edgeFinset ≤ card V ^ 2 := by
    rw [← two_part_counts p]
    have hs : 4 * (partSize p 0 * partSize p 1) ≤ (partSize p 0 + partSize p 1)^2 := by
      generalize partSize p 0 = a
      generalize partSize p 1 = b
      have : 4 * ((a : ℤ) * b) ≤ (a + b)^2 := by nlinarith [sq_nonneg ((a : ℤ) - b)]
      exact_mod_cast this
    omega
  refine ⟨hq, fun ho => ?_⟩
  have hp : Odd (card V ^ 2) := ho.pow
  obtain ⟨m, hm⟩ := hp
  omega

theorem part_extremal (hk : 0 < k) (h : Partite G p) :
    #G.edgeFinset ≤ #(turanGraph (card V) k).edgeFinset ∧
    (#G.edgeFinset = #(turanGraph (card V) k).edgeFinset ↔
      Nonempty (G ≃g turanGraph (card V) k)) := by
  have hc : G.Colorable k := ⟨Coloring.mk p (fun hxy => h.2 hxy)⟩
  exact turan_extremal G hk (hc.cliqueFree (by omega))
end

theorem choose_next (a : ℕ) : (a + 1).choose 2 = a + a.choose 2 := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right]

theorem choose_sum (a b : ℕ) :
    (a + b).choose 2 = a.choose 2 + a * b + b.choose 2 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← add_assoc, choose_next, ih, choose_next]
    ring

theorem turan_count (n k : ℕ) (hk : 0 < k) :
    #(turanGraph n k).edgeFinset =
      (n - n / k).choose 2 + (k - 1) * (n / k + 1).choose 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < k
    · rw [card_edgeFinset_turanGraph, Nat.mod_eq_of_lt small, Nat.div_eq_of_lt small]
      simp
    let t := n - k
    have step : n = t + k := by omega
    have ht : t / k ≤ t := Nat.div_le_self t k
    rw [step, card_edgeFinset_turanGraph_add, ih t (by omega), Nat.add_div_right t hk,
      show t + k - (t/k + 1) = t - t/k + (k-1) by omega, choose_sum (t - t/k) (k-1),
      choose_next (t/k+1)]
    have split : k.choose 2 = k - 1 + (k - 1).choose 2 := by
      simpa [Nat.sub_add_cancel hk] using choose_next (k-1)
    rw [split]
    conv_lhs =>
      enter [1, 2, 1]
      rw [← Nat.sub_add_cancel ht]
    ring

end Xu
