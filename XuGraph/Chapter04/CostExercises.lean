import XuGraph.Chapter04.CostInstances
import XuGraph.Chapter04.InfiniteCaps

namespace Xu
open FlowTable
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

namespace FlowTable
variable {n m : ℕ} (T : FlowTable n m) (b : Fin m → ℤ)

theorem output_eq {g : Fin m → ℕ} {v c : ℤ} (h : (T.priced b).Optimal (lift g))
    (a : T.quantity g = v) (u : expense b g = c) :
    T.quantity (T.klein b).result = v ∧ expense b (T.klein b).result = c ∧
    T.quantity (T.successive b).result = v ∧ expense b (T.successive b).result = c := by
  have t := (T.klein_solution b).2
  have e : T.network.value (lift (T.klein b).result) = T.network.value (lift g) :=
    (h.1.2 _ t.1.1).antisymm (t.1.2 _ h.1.1)
  have l := (t.2.2 _ h.1.1 e.symm).antisymm (h.2.2 _ t.1.1 e)
  rw [T.expense_eq,T.expense_eq,u] at l
  rw [← T.quantity_eq,← T.quantity_eq,a] at e
  rw [← (T.both b).1,← (T.both b).2]
  exact ⟨by exact_mod_cast e,by exact_mod_cast l,by exact_mod_cast e,by exact_mod_cast l⟩

end FlowTable

namespace TransportA
abbrev C := T.priced b
def π : Fin 5 → ℤ := ![0,4,2,5,7]
def S : Finset (Fin 5) := {0,1,2,3}

theorem best : C.Optimal (lift g) ∧ C.net.value (lift g) = 11 ∧ C.cost (lift g) = 55 := by
  have t := T.optimum b g (S := S) (k := 11) (by decide +kernel) π (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel)
  rw [show expense b g = 55 by decide +kernel] at t
  exact_mod_cast t

theorem computed :
    T.quantity (T.klein b).result = 11 ∧ expense b (T.klein b).result = 55 ∧
    T.quantity (T.successive b).result = 11 ∧ expense b (T.successive b).result = 55 :=
  T.output_eq b best.1 (by decide +kernel) (by decide +kernel)

end TransportA

namespace TransportB
abbrev C := T.priced b
def π : Fin 7 → ℤ := ![0,0,4,3,2,6,6]
def S : Finset (Fin 7) := {0}
def U : Set (Fin 13) := {i | 2 ≤ i.val ∧ i.val ≤ 10}

theorem side : IsSide (n := 5) S := by decide

theorem best : C.Optimal (lift g) ∧ C.net.value (lift g) = 3 ∧ C.cost (lift g) = 10 := by
  have t := T.optimum b g (k := 3) (by decide +kernel) π (by decide +kernel)
    side (by decide +kernel) (by decide +kernel)
  rw [show expense b g = 10 by decide +kernel] at t
  exact_mod_cast t

theorem unlimited : C.BestUnbounded U (lift g) := by
  apply C.optimal_unbounded U best.1 (T.cut S side)
  · erw [T.cut_cost,best.2.1,show T.cost S = 3 by decide +kernel]
    norm_num
  · change ∀ e : Fin 13, (2 ≤ e.val ∧ e.val ≤ 10) → ¬
      ((T.ends e).1 ∈ S ∧ (T.ends e).2 ∉ S)
    decide +kernel
  intro i m
  have k : ∀ e : Fin 13, (2 ≤ e.val ∧ e.val ≤ 10) → g e < T.limit e := by decide +kernel
  exact Nat.cast_lt.mpr (k i m)

theorem computed :
    T.quantity (T.klein b).result = 3 ∧ expense b (T.klein b).result = 10 ∧
    T.quantity (T.successive b).result = 3 ∧ expense b (T.successive b).result = 10 :=
  T.output_eq b best.1 (by decide +kernel) (by decide +kernel)

end TransportB
end Xu
