import XuGraph.Chapter07.DistanceTransitive
import XuGraph.Chapter01.Kings

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace UGraph

theorem unit_iff (s : G.Simple) (x y : V) : G.distance x y = 1 ↔ G.Adj x y := by
  constructor
  · intro h
    exact (Chain.distance_one.mp h.le).resolve_left (by
      rintro rfl
      simp [distance,Chain.distance_self] at h)
  intro a
  refine le_antisymm (Chain.distance_one.mpr (.inr a)) (le_of_not_gt fun h => ?_)
  have e : x = y := Chain.distance_zero.mp (ENat.lt_one_iff_eq_zero.mp h)
  subst y
  exact (G.toSimpleGraph s).loopless.irrefl x a

theorem nonadjacent_two (n : x ≠ y) (h : ¬G.Adj x y) (t : ∃ z, G.Adj x z ∧ G.Adj y z) :
    G.distance x y = 2 := by
  obtain ⟨z,a,b⟩ := t
  refine le_antisymm (Chain.distance_two.mpr (.inr (.inr ⟨z,a,G.adj_symm b⟩))) ?_
  rw [show (2 : ℕ∞) = 1+1 by norm_num]
  apply (ENat.add_one_le_iff (m := 1) (by decide)).mpr
  exact lt_of_not_ge fun le => h ((Chain.distance_one.mp le).resolve_left n)

variable [Fintype V]

def shared (G : UGraph V E) (x y : V) := #{z | G.Adj x z ∧ G.Adj y z}

def valency (G : UGraph V E) (x : V) := #{z | G.Adj x z}

theorem zero_layer (G : UGraph V E) (x y : V) :
    G.sectionSize x y 0 = if G.Adj x y then 1 else 0 := by
  have eq : G.Adj y x ↔ G.Adj x y := ⟨G.adj_symm,G.adj_symm⟩
  simp only [sectionSize,distance,Nat.cast_zero,Chain.distance_zero]
  by_cases h : G.Adj x y
  · rw [if_pos h]
    have f : (univ.filter fun z => G.Adj y z ∧ x = z) = {x} := by
      ext z
      simp only [mem_filter,mem_univ,true_and,mem_singleton]
      exact ⟨fun t => t.2.symm,by rintro rfl; exact ⟨eq.mpr h,rfl⟩⟩
    rw [f,card_singleton]
  rw [if_neg h,card_eq_zero,filter_eq_empty_iff]
  rintro z _ ⟨g,rfl⟩
  exact h (eq.mp g)

theorem one_layer (s : G.Simple) (x y : V) :
    G.sectionSize x y 1 = G.shared x y := by
  simp only [sectionSize,shared,Nat.cast_one,unit_iff s,and_comm]

omit [Fintype V] in
theorem small_layers (h : G.diameter ≤ 2) (x z : V) :
    G.distance x z = 0 ∨ G.distance x z = 1 ∨ G.distance x z = 2 := by
  have le : G.distance x z ≤ 2 := Chain.diameter_le.mp h x z
  by_cases a : G.distance x z ≤ 1
  · by_cases e : G.distance x z < 1
    · exact .inl (ENat.lt_one_iff_eq_zero.mp e)
    exact .inr (.inl (le_antisymm a (not_lt.mp e)))
  refine .inr (.inr (le_antisymm le ?_))
  rw [show (2 : ℕ∞) = 1+1 by norm_num]
  exact (ENat.add_one_le_iff (m := 1) (by decide)).mpr (not_le.mp a)

theorem sum_layers (h : G.diameter ≤ 2) (x y : V) :
    G.sectionSize x y 0 + G.sectionSize x y 1 + G.sectionSize x y 2 = G.valency y := by
  simp only [sectionSize,valency,Finset.card_filter,← sum_add_distrib,Nat.cast_zero,
    Nat.cast_one,Nat.cast_ofNat]
  apply sum_congr rfl
  intro z _
  rcases small_layers h x z with e|e|e <;> simp [e]

theorem beyond (h : G.diameter ≤ 2) (x y : V) : G.sectionSize x y 3 = 0 := by
  rw [sectionSize,card_eq_zero,filter_eq_empty_iff]
  intro z _
  rcases small_layers h x z with e|e|e <;> simp [e]

theorem valency_count [Fintype E] [DecidableEq V] (s : G.Simple) (x : V) :
    G.valency x = G.degree x := by
  rw [G.simple_degree s,← SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.neighborFinset_eq_filter]
  congr 1

theorem DistanceRegular.valencies (s : G.Simple) (h : G.DistanceRegular) :
    ∃ k, ∀ x, G.valency x = k := by
  obtain ⟨_,c,a,b,t⟩ := h
  refine ⟨b 0,fun x => ?_⟩
  have d := (t 0 x x (by simp [distance,Chain.distance_self])).2.2
  simpa [one_layer s,shared,valency] using d

theorem DistanceRegular.regular [Fintype E] [DecidableEq V] (s : G.Simple) (h : G.DistanceRegular) :
    ∃ k, G.Regular k := by
  obtain ⟨k,h⟩ := h.valencies s
  exact ⟨k,fun x => (valency_count s x).symm.trans (h x)⟩

end UGraph

end
end Xu
