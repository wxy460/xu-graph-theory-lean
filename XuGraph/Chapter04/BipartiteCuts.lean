import XuGraph.Chapter04.LocalCuts

namespace Xu.UGraph
open Finset SymmetricCut
open scoped Classical
variable {V E : Type*} (G : UGraph V E) {p : V → Bool} {k : ℕ}

def signAt (p : V → Bool) (b : Bool) (v : V) : ℤ := if p v = b then 1 else -1

theorem part_loopless (h : G.Bipartition p) : ∀ e, ¬ G.Loop e := by
  intro e he
  obtain ⟨⟨u,v⟩,m⟩ := Sym2.mk_surjective (G.ends e)
  have a : G.ends e = s(u,v) := m.symm
  have d := h.2 u v ⟨e,a⟩
  simp [Loop,a] at he
  exact d (congrArg _ he)

variable [Fintype V] [Fintype E] [DecidableEq V]

omit [Fintype E] in
theorem part_delta (h : G.Bipartition p) (b : Bool) (S : Set V) (e : E) :
    |∑ v ∈ S.toFinset, signAt p b v * multiplicity v (G.ends e)| =
    if e ∈ G.cut S then 1 else 0 := by
  obtain ⟨⟨u,v⟩,m⟩ := Sym2.mk_surjective (G.ends e)
  have a : G.ends e = s(u,v) := m.symm
  have d := h.2 u v ⟨e,a⟩
  have opp : signAt p b u = -signAt p b v := by
    unfold signAt
    cases i : p u <;> cases j : p v <;> cases b <;> simp_all
  simp only [G.sides a,a,multiplicity,Sym2.lift_mk,Nat.cast_add,mul_add,
    apply_ite Nat.cast,Nat.cast_one,Nat.cast_zero,mul_ite,mul_one,mul_zero,sum_add_distrib,
    sum_ite_eq,Set.mem_toFinset]
  by_cases i : u ∈ S <;> by_cases j : v ∈ S <;> simp [i,j,opp] <;>
    unfold signAt <;> split <;> decide

theorem part_imbalance (h : G.Bipartition p) (r : G.Regular k) (b : Bool) (S : Set V) :
    |(∑ v ∈ S.toFinset, signAt p b v) * k| ≤ ((G.cutFin S).card : ℤ) := by
  rw [sum_mul,G.cut_card,Nat.cast_sum]
  simp_rw [show ∀ v, signAt p b v * (k : ℤ) =
    ∑ e, signAt p b v * (multiplicity v (G.ends e) : ℤ) from fun v => by
      rw [← r v,degree,Nat.cast_sum,mul_sum]]
  rw [sum_comm]
  refine le_trans (abs_sum_le_sum_abs _ _) (le_of_eq (sum_congr rfl fun e _ => ?_))
  rw [G.part_delta h b]
  split <;> simp

theorem small_part (h : G.Bipartition p) (r : G.Regular k) (b : Bool)
    {S : Set V} (l : (G.cutFin S).card < k) : ∑ v ∈ S.toFinset, signAt p b v = 0 := by
  have z := G.part_imbalance h r b S
  rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg k)] at z
  by_contra m
  have w : (1 : ℤ) ≤ |∑ v ∈ S.toFinset, signAt p b v| := by
    have := abs_pos.mpr m
    omega
  have := mul_le_mul_of_nonneg_right w (Int.natCast_nonneg k)
  omega

end Xu.UGraph
