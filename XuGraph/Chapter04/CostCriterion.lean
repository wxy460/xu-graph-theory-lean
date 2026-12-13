import XuGraph.Chapter04.NegativeCycles

namespace Xu
open Finset
variable {V E : Type*}

namespace CapacityNetwork
variable [Fintype E] [Fintype V] [DecidableEq V] (N : CapacityNetwork V E)

theorem price_balance {f : E → ℝ} (h : N.Flow f) (π : V → ℝ) :
    ∑ e, f e * (π (N.graph.head e) - π (N.graph.tail e)) =
      N.value f * (π N.sink - π N.source) := by
  have split (v : V) : -N.net f v =
      (if N.sink = v then N.value f else 0) - (if N.source = v then N.value f else 0) := by
    by_cases t : N.source = v
    · subst v; simp [value,N.distinct.symm]
    by_cases s : N.sink = v
    · subst v; simp [N.balance f h,N.distinct]
    simp [t,s,h.2 v (Ne.symm t) (Ne.symm s)]
  calc
    _ = ∑ v, -N.net f v * π v := by
      simp only [net,← Finset.sum_neg_distrib,Finset.sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro e _
      simp [sub_mul,ite_mul,sum_sub_distrib,mul_sub]
    _ = _ := by
      simp_rw [split]
      simp [sub_mul,ite_mul,sum_sub_distrib,mul_sub]

end CapacityNetwork

namespace CostNetwork
variable (C : CostNetwork V E) {f g : E → ℝ} {π : V → ℝ}

theorem prices_iff :
    C.Prices f π ↔
      (∀ e, f e < C.net.weight e → π (C.net.graph.head e) - π (C.net.graph.tail e) ≤ C.price e) ∧
      (∀ e, 0 < f e → C.price e ≤ π (C.net.graph.head e) - π (C.net.graph.tail e)) := by
  constructor
  · intro h
    constructor
    · intro e t
      have v := h (e,false) (sub_pos.mpr t)
      change π (C.net.graph.head e) ≤ π (C.net.graph.tail e) + C.price e at v
      linarith
    intro e t
    have v := h (e,true) t
    change π (C.net.graph.tail e) ≤ π (C.net.graph.head e) + - C.price e at v
    linarith
  rintro ⟨a,b⟩ ⟨e,_|_⟩ h
  · change π (C.net.graph.head e) ≤ π (C.net.graph.tail e) + C.price e
    linarith [a e (sub_pos.mp h)]
  change π (C.net.graph.tail e) ≤ π (C.net.graph.head e) + - C.price e
  linarith [b e h]

variable [Fintype E] [Fintype V] [DecidableEq V]

theorem cost_lower (a : C.net.Flow f) (b : C.net.Flow g) (p : C.Prices f π) :
    (C.net.value g - C.net.value f) * (π C.net.sink - π C.net.source) ≤ C.cost g - C.cost f := by
  rw [sub_mul,← C.net.price_balance b,← C.net.price_balance a,cost,cost,
    ← sum_sub_distrib,← sum_sub_distrib]
  apply sum_le_sum
  intro e _
  rw [← sub_mul,← sub_mul]
  obtain ⟨u,v⟩ := C.prices_iff.mp p
  rcases lt_trichotomy (f e) (g e) with h|h|h
  · exact mul_le_mul_of_nonneg_left (u e (h.trans_le (b.1 e).2)) (sub_nonneg.mpr h.le)
  · simp [h]
  exact mul_le_mul_of_nonpos_left (v e ((b.1 e).1.trans_lt h)) (sub_nonpos.mpr h.le)

theorem cheapest_of_prices (a : C.net.Flow f) (p : C.Prices f π) : C.Cheapest f := by
  refine ⟨a,fun g b k => ?_⟩
  have q := C.cost_lower a b p
  rw [k,sub_self,zero_mul] at q
  exact sub_nonneg.mp q

variable [DecidableEq E]

theorem cheapest_iff_cycles (a : C.net.Flow f) :
    C.Cheapest f ↔ ∀ ⦃x⦄ (p : C.walk x x), C.AugmentingCycle f p → 0 ≤ C.charge p := by
  constructor
  · exact fun h x p t => le_of_not_gt fun k => C.no_profit h ⟨x,p,t,k⟩
  intro t
  have j : ¬C.Profitable f := by
    rintro ⟨x,p,h,b⟩
    exact b.not_ge (t p h)
  obtain ⟨π,h⟩ := C.potential_iff.mpr (mt C.profitable_iff.mpr j)
  exact C.cheapest_of_prices a h

theorem cheapest_iff_no_negative (a : C.net.Flow f) :
    C.Cheapest f ↔ ¬ C.Negative f := by
  refine ⟨fun h g => C.no_profit h (C.profitable_iff.mpr g),fun h => ?_⟩
  obtain ⟨π,p⟩ := C.potential_iff.mpr h
  exact C.cheapest_of_prices a p

theorem cheapest_iff_prices (a : C.net.Flow f) :
    C.Cheapest f ↔ ∃ π, C.Prices f π :=
  (C.cheapest_iff_no_negative a).trans C.potential_iff.symm

end CostNetwork
end Xu
