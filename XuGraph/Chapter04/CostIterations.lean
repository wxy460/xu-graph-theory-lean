import XuGraph.Chapter04.CostUpdates

namespace Xu.FlowTable
open Finset
variable {n m : ℕ} (T : FlowTable n m) (b : Fin m → ℤ)

abbrev Selector (m : ℕ) := (Fin m → ℕ) → Option (List (Fin m × Bool))

structure Ledger (m : ℕ) where
  result : Fin m → ℕ
  history : List ((Fin m → ℕ) × List (Fin m × Bool))

def Ledger.before (r : Ledger m) (f : Fin m → ℕ) (l : List (Fin m × Bool)) : Ledger m :=
  ⟨r.result,(f,l) :: r.history⟩

def calculate (select : Selector m) : ℕ → (Fin m → ℕ) → Ledger m
  | 0, f => ⟨f,[]⟩
  | k+1, f =>
    match select f with
    | none => ⟨f,[]⟩
    | some l => (calculate select k (Marking.change T.limit f l).1).before f l

inductive Execution (select : Selector m) : (Fin m → ℕ) → Ledger m → Prop
  | stop (f) (s : select f = none) : Execution select f ⟨f,[]⟩
  | advance (f) (l) (s : select f = some l) (r)
      (next : Execution select (Marking.revise T.limit f l) r) : Execution select f (r.before f l)

theorem calculate_correct (select : Selector m) (I : (Fin m → ℕ) → Prop)
    (d : (Fin m → ℕ) → ℤ) (nn : ∀ f, I f → 0 ≤ d f)
    (step : ∀ f, I f → ∀ l, select f = some l →
      I (Marking.revise T.limit f l) ∧ d (Marking.revise T.limit f l) < d f)
    {f} (a : I f) {k : ℕ} (p : d f < k) :
    T.Execution select f (T.calculate select k f) ∧ I (T.calculate select k f).result ∧
      select (T.calculate select k f).result = none := by
  induction k generalizing f with
  | zero => have := nn f a; omega
  | succ k ih =>
    rw [calculate]
    cases s : select f with
    | none => exact ⟨.stop f s,a,s⟩
    | some l =>
      obtain ⟨h,t⟩ := step f a l s
      obtain ⟨r,v,q⟩ := ih h (by omega)
      exact ⟨.advance _ _ s _ r,v,q⟩

def costLeft (f : Fin m → ℕ) :=
  expense b f + ∑ e, ((T.limit e : ℤ) * |b e|)

def quantity (f : Fin m → ℕ) : ℤ := (T.sent f 0 : ℤ) - T.received f 0

def capacityLeft (f : Fin m → ℕ) := (∑ e, (T.limit e : ℤ)) - T.quantity f

theorem quantity_eq (f : Fin m → ℕ) : (T.quantity f : ℝ) = T.network.value (lift f) := by
  change _ = T.network.net (lift f) 0
  rw [T.net_lift]
  simp [quantity]

theorem cost_left_nonneg {f} (t : T.Valid f) : 0 ≤ T.costLeft b f := by
  rw [costLeft,expense,← sum_add_distrib]
  apply sum_nonneg
  intro i _
  have u : (f i : ℤ) ≤ T.limit i := by exact_mod_cast t.1 i
  have l := mul_le_mul_of_nonneg_left (neg_le_abs (b i)) (Int.natCast_nonneg (f i))
  have k := mul_le_mul_of_nonneg_right u (abs_nonneg (b i))
  linarith

theorem capacity_left_nonneg {f} (t : T.Valid f) : 0 ≤ T.capacityLeft f := by
  have r : T.sent f 0 ≤ ∑ i, T.limit i := by
    apply sum_le_sum
    intro i _
    split
    · exact t.1 i
    exact Nat.zero_le _
  rw [capacityLeft,quantity,← Nat.cast_sum]
  omega

theorem cheaper_table {f g} (a : (T.priced b).Cancel (lift g) (lift f)) :
    T.costLeft b g < T.costLeft b f := by
  have r := (T.priced b).cheaper a
  rw [T.expense_eq,T.expense_eq] at r
  exact add_lt_add_left (by exact_mod_cast r : expense b g < expense b f) _

theorem greater_table {f g} (a : (T.priced b).Successive (lift g) (lift f)) :
    T.capacityLeft g < T.capacityLeft f := by
  have r : (T.quantity f : ℝ) < T.quantity g := by
    rw [T.quantity_eq,T.quantity_eq];exact ((T.priced b).successive_gain a).2
  exact sub_lt_sub_left (by exact_mod_cast r : T.quantity f < T.quantity g) _

end Xu.FlowTable
