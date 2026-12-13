import XuGraph.Chapter04.PostalExistence
import XuGraph.Chapter04.CutValue

namespace Xu.DGraph
open Finset
variable {V E : Type*} [Fintype E] [DecidableEq V] (D : DGraph V E)

def shortage (v : V) : ℕ := D.inDegree v - D.outDegree v
def surplus (v : V) : ℕ := D.outDegree v - D.inDegree v
def rho (v : V) : ℤ := D.inDegree v - (D.outDegree v : ℤ)

theorem imbalance_split (v : V) : D.rho v = (D.shortage v : ℤ) - D.surplus v ∧
    (0 < D.rho v ↔ 0 < D.shortage v) ∧ (D.rho v < 0 ↔ 0 < D.surplus v) := by
  unfold rho shortage surplus; omega

theorem shortage_eq (v : V) :
    D.outDegree v + D.shortage v = D.inDegree v + D.surplus v := by
  unfold shortage surplus;omega

theorem duplicate_degrees (n : E → ℕ) (x : V) :
    (D.postalCopies n).outDegree x = D.outDegree x + (∑ i, if D.tail i = x then n i else 0) ∧
    (D.postalCopies n).inDegree x = D.inDegree x + ∑ i, if D.head i = x then n i else 0 := by
  have f (g : E → V) :
      (∑ a : Σ i, Fin (n i + 1), if g a.1 = x then 1 else (0 : ℕ)) =
        (∑ i, if g i = x then 1 else 0) + ∑ i, if g i = x then n i else 0 := by
    rw [Fintype.sum_sigma,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    change (∑ _ : Fin (n i + 1), if g i = x then 1 else (0 : ℕ)) = _
    by_cases h : g i = x <;> simp [h,Nat.add_comm]
  exact ⟨f D.tail,f D.head⟩

theorem balanced_copies_iff (n : E → ℕ) :
    (D.postalCopies n).Balanced ↔ ∀ v, D.divergence (fun i => (n i : ℝ)) v =
      (D.shortage v : ℝ) - D.surplus v := by
  apply forall_congr'
  intro v
  obtain ⟨ho,hi⟩ := D.duplicate_degrees n v
  rw [BalancedAt,ho,hi,divergence,sum_sub_distrib]
  have d : (D.outDegree v : ℝ) + D.shortage v = D.inDegree v + (D.surplus v : ℝ) := by
    exact_mod_cast D.shortage_eq v
  rw [← Nat.cast_inj (R := ℝ),Nat.cast_add,Nat.cast_add,Nat.cast_sum,Nat.cast_sum]
  simp only [Nat.cast_ite,Nat.cast_zero]
  constructor <;> intro eq <;> linarith

variable [Fintype V]

def postalDemand := ∑ v, D.shortage v

theorem demand_total : D.postalDemand = ∑ v, D.surplus v := by
  have eq := sum_congr (s₁ := univ) rfl fun v _ => D.shortage_eq v
  rw [sum_add_distrib,sum_add_distrib,D.degree_sums.1,D.degree_sums.2] at eq
  exact Nat.add_left_cancel eq

theorem demand_zero : D.postalDemand = 0 ↔ D.Balanced := by
  constructor
  · intro z v
    have u : D.shortage v = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp z v (mem_univ _)
    have t : D.surplus v = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp (D.demand_total.symm.trans z) v
        (mem_univ _)
    simpa [u,t] using D.shortage_eq v
  intro h
  exact sum_eq_zero fun v _ => Nat.sub_eq_zero_of_le (h v).symm.le

theorem two_classes (h : ¬D.Balanced) :
    {v | 0 < D.rho v}.Nonempty ∧ {v | D.rho v < 0}.Nonempty := by
  have z := Nat.pos_of_ne_zero (mt D.demand_zero.mp h)
  obtain ⟨u,_,a⟩ := (sum_pos_iff_of_nonneg (f := D.shortage) (fun _ _ => Nat.zero_le _)).mp z
  rw [D.demand_total] at z
  obtain ⟨v,_,b⟩ := (sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp z
  exact ⟨⟨u,(D.imbalance_split u).2.1.mpr a⟩,⟨v,(D.imbalance_split v).2.2.mpr b⟩⟩

end Xu.DGraph
