import XuGraph.Chapter01.MooreThreeMatrix

namespace Xu
open Finset Matrix
open scoped Classical
noncomputable section
namespace UGraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
  {G : UGraph V E} {d k : ℕ}

theorem cubic_trace_recurrence (h : G.DegreeDiameter 3 3) (n : G.order = 22) (i : ℕ) :
    trace (G.adjMatrix^(i+3)) + trace (G.adjMatrix^(i+2)) =
    22 * 3^i + 4 * trace (G.adjMatrix^(i+1)) + 2 * trace (G.adjMatrix^i) := by
  have reg := regular_of_tight h (by rw [n];decide)
  have p := congrArg (fun M => trace (G.adjMatrix ^ i * M)) (cubic_moore_identity h n)
  simp only [Matrix.mul_add,← pow_add,Matrix.mul_smul,Matrix.mul_one,Matrix.trace_add,
    Matrix.trace_smul,regular_total_trace reg,n,smul_eq_mul] at p
  rw [pow_succ]
  exact p

theorem cubic_no_twenty_two (h : G.DegreeDiameter 3 3) (n : G.order = 22) : False := by
  have t := tight_traces h (by rw [n]; decide)
  rw [n] at t
  have c := cubic_trace_recurrence h n
  have a := c 0
  have b := c 1
  have d := c 2
  have e := c 3
  have f := c 4
  have card : Fintype.card V = 22 := n
  norm_num [trace_one,card] at a b d e f
  have num : trace (G.adjMatrix ^ 7) = 528 := by omega
  have dv := prime_closed_walks 7 (by decide) _ t.1
  rw [num] at dv
  exact (by decide : ¬ 7 ∣ 528) dv

theorem bound_three_three : maximumOrder 3 3 ≤ 20 := by
  by_cases pos : (orders 3 3).Nonempty
  · obtain ⟨V,E,G,v,e,de,h,eq⟩ := maximum_mem pos
    have bound : G.order ≤ 22 := by
      rw [eq]
      exact (order_bound (maximum_mem pos)).trans (by decide)
    by_contra! n
    have reg := regular_of_tight h (by
      rw [eq]
      exact lt_of_le_of_lt (b := 20) (by decide) n)
    obtain ⟨m,hm⟩ := G.odd_regular_even_order ⟨1,rfl⟩ reg
    exact cubic_no_twenty_two h (by omega)
  simp [maximumOrder,Set.not_nonempty_iff_eq_empty.mp pos]

end UGraph

end
end Xu
