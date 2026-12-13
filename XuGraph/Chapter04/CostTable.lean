import XuGraph.Chapter04.Auxiliary
import XuGraph.Chapter04.BookFlows

namespace Xu.FlowTable
open Finset
variable {n m : ℕ} (T : FlowTable n m) (b : Fin m → ℤ) (f : Fin m → ℕ)

def priced : CostNetwork (Fin (n+2)) (Fin m) := ⟨T.network,fun i => b i⟩

def expense (b : Fin m → ℤ) (f : Fin m → ℕ) : ℤ := ∑ i, (f i : ℤ) * b i

abbrev Dual (p : Fin (n+2) → ℤ) :=
  (∀ e, f e < T.limit e → p (T.ends e).2 - p (T.ends e).1 ≤ b e) ∧
  (∀ e, 0 < f e → b e ≤ p (T.ends e).2 - p (T.ends e).1)

theorem pricing (p : Fin (n+2) → ℤ) (d : T.Dual b f p) :
    (T.priced b).Prices (lift f) (fun v => p v) := by
  apply (T.priced b).prices_iff.mpr
  constructor
  · intro e t
    have r := d.1 e (Nat.cast_lt (α := ℝ) |>.mp t)
    change (p (T.ends e).2 : ℝ) - p (T.ends e).1 ≤ b e
    exact_mod_cast r
  intro e t
  have r := d.2 e (Nat.cast_pos (α := ℝ) |>.mp t)
  change (b e : ℝ) ≤ (p (T.ends e).2 : ℝ) - p (T.ends e).1
  exact_mod_cast r

theorem cheapest (h : T.Valid f) (p : Fin (n+2) → ℤ) (d : T.Dual b f p) :
    (T.priced b).Cheapest (lift f) :=
  (T.priced b).cheapest_of_prices (T.valid h).1 (T.pricing b f p d)

theorem expense_eq : (T.priced b).cost (lift f) = expense b f := by
  simp [CostNetwork.cost,priced,lift,expense]

theorem optimum {S : Finset (Fin (n+2))} {k : ℕ} (h : T.Valid f) (p : Fin (n+2) → ℤ)
    (d : T.Dual b f p) (s : IsSide S) (v : T.sent f 0 = k + T.received f 0) (t : T.cost S = k) :
    (T.priced b).Optimal (lift f) ∧ T.network.value (lift f) = k ∧
      (T.priced b).cost (lift f) = expense b f := by
  obtain ⟨a,_,j,_⟩ := T.solution h s v t
  exact ⟨⟨a,T.cheapest b f h p d⟩,j,T.expense_eq b f⟩

end Xu.FlowTable
