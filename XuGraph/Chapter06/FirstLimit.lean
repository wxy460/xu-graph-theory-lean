import XuGraph.Chapter06.FirstCount

namespace Xu.UGraph
namespace DegreeRace
open Finset
open scoped Classical
variable {V E : Type*} [Fintype E] [DecidableEq E] {A S T : Finset E}
  {U W : Finset (Finset E)} {a b d n q r t L : ℕ}

open Filter
open scoped Topology

theorem ratio {a b L c : ℕ} (l : a ≤ b) (u : 0 < b) (v : 0 < L)
    (h : L*(b-a) ≤ c*b) {ε : ℝ} (t : c < L*ε) : dist ((a : ℝ)/b) 1 < ε := by
  have p : (0 : ℝ) < b := by exact_mod_cast u
  have q : (0 : ℝ) < L := by exact_mod_cast v
  have e : (a : ℝ) / b ≤ 1 := (div_le_iff₀ p).mpr (by simpa using (Nat.cast_le.mpr l : (a : ℝ) ≤ b))
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr e),neg_sub,sub_lt_comm]
  rw [lt_div_iff₀ p]
  have m : (L : ℝ) * ((b : ℝ) - a) ≤ (c : ℝ)*b := by
    rw [← Nat.cast_sub l]
    exact_mod_cast h
  apply lt_of_mul_lt_mul_left _ q.le
  nlinarith only [m,mul_lt_mul_of_pos_right t p]

theorem tends (a b : ℕ → ℕ) (c : ℕ)
    (h : ∀ L : ℕ, 0 < L → ∃ N, ∀ n ≥ N, a n ≤ b n ∧ 0 < b n ∧ L*(b n-a n) ≤ c*b n) :
    Tendsto (fun n => (a n : ℝ)/b n) atTop (𝓝 1) := by
  apply Metric.tendsto_atTop.mpr
  intro ε e
  obtain ⟨L,l⟩ := exists_nat_gt ((c : ℝ)/ε)
  have v := (div_lt_iff₀ e).mp l
  have p : 0 < L := Nat.pos_of_ne_zero fun z => by simp [z] at v; exact (Nat.cast_nonneg _).not_gt v
  obtain ⟨N,d⟩ := h L p
  refine ⟨N,fun n u => ?_⟩
  obtain ⟨j,k,m⟩ := d n u
  exact ratio j k p m v

noncomputable def proportion (n : ℕ) (o : Bool) : ℝ :=
  ((good n o).card : ℝ)/(sample n o).card

theorem erdos_wilson (o : Bool) :
    Tendsto (fun n => proportion n o) atTop (𝓝 1) := by
  refine tends (fun n => (good n o).card) (fun n => (sample n o).card) 6 ?_
  intro L p
  refine ⟨threshold L+1,fun n e => ?_⟩
  have u : 0 < n := by omega
  have v := two n u
  have w := enough n u o
  refine ⟨card_le_card (show good n o ⊆ sample n o from filter_subset _ _),?_,?_⟩
  · exact Nat.le_of_mul_le_mul_left (show 2*1 ≤ 2*(sample n o).card from v.trans w) (by decide)
  exact bounded p (by omega) u o

end DegreeRace

end Xu.UGraph
