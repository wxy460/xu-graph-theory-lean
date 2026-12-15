import XuGraph.Chapter01.LineObstructions
import XuGraph.Chapter01.CompleteSpectrum
import XuGraph.Chapter01.MooreThreeMatrix

namespace Xu
open Finset Matrix
open scoped Classical
noncomputable section
namespace UGraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
  {G : UGraph V E} {d k : ℕ}

theorem table_regular (s : G.Simple) (link : V → V → Bool)
    (same : ∀ x y, G.Adj x y ↔ link x y = true)
    (r : ∀ x, #{y | link x y = true} = d) : G.Regular d := by
  intro x
  rw [← G.adj_row,← r x,card_filter]
  apply sum_congr rfl
  intro y _
  have t := (G.adj_pos x y).trans (same x y)
  rcases G.simple_adj_value s x y with e|e <;> simp [e] at t ⊢ <;> simp [t]

omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem diameter_two_table (link : V → V → Bool)
    (same : ∀ x y, G.Adj x y ↔ link x y = true)
    (t : ∀ x y, x = y ∨ link x y = true ∨ ∃ z, link x z = true ∧ link z y = true) :
    G.diameter ≤ (2:ℕ) := by
  apply Chain.diameter_le.mpr
  intro x y
  rw [Nat.cast_ofNat,Chain.distance_two]
  simp_rw [← same] at t
  exact t x y

omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem diameter_three_table (link : V → V → Bool)
    (same : ∀ x y, G.Adj x y ↔ link x y = true)
    (t : ∀ x y, x = y ∨ link x y = true ∨ ∃ z, link x z = true ∧
      (link z y = true ∨ ∃ w, link z w = true ∧ link w y = true)) :
    G.diameter ≤ (3:ℕ) := by
  simp_rw [← same] at t
  apply Chain.diameter_le.mpr
  intro x y
  rcases or_assoc.mpr (t x y) with a|⟨z,b,c⟩
  · exact (Chain.distance_one.mpr a).trans (by norm_num)
  rw [show ((3:ℕ):ℕ∞) = 1+2 by norm_num]
  exact (Chain.triangle _ x z y).trans
    (add_le_add (Chain.distance_one.mpr (.inr b)) (Chain.distance_two.mpr (.inr c)))

theorem diameter_exact (h : G.DegreeDiameter d (k+1)) (n : undirectedMoore d k < G.order) :
    G.diameter = ↑(k+1 : ℕ) := by
  refine le_antisymm h.2 ?_
  rw [Nat.cast_add,Nat.cast_one]
  apply (ENat.add_one_le_iff (ENat.coe_ne_top k)).mpr
  apply lt_of_not_ge
  intro le
  have t := G.moore_bound le
  rw [h.1] at t
  exact (not_lt_of_ge t) n

theorem maximum_witness {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (G : UGraph V E) (h : G.DegreeDiameter d k) (up : maximumOrder d k ≤ G.order) :
    G.Maximum d k := ⟨h,le_antisymm (le_csSup (order_bounded _ _) (G.order_mem h)) up⟩

end UGraph

end
end Xu
