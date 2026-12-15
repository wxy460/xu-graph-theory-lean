import XuGraph.Chapter01.MooreRepeats

namespace Xu
open Finset Matrix
open scoped Classical
noncomputable section
namespace UGraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
  {G : UGraph V E} {d k : ℕ}

theorem repeat_walk_traces (h : G.DegreeDiameter 4 2) (n : G.order = 16) (i : ℕ) :
    trace (G.adjMatrix ^ (i+2)) + trace (G.adjMatrix ^ (i+1)) =
    16 * 4^i + 3 * trace (G.adjMatrix ^ i) + trace (G.adjMatrix ^ i * G.repeatMatrix) := by
  have reg := regular_of_tight h (by rw [n];decide)
  have t := congrArg (fun M => trace (G.adjMatrix ^ i * M)) (repeat_identity h n)
  simp only [Matrix.mul_add,← pow_add,Matrix.mul_smul,Matrix.mul_one,Matrix.trace_add,
    Matrix.trace_smul,regular_total_trace reg,n,smul_eq_mul] at t
  rw [pow_succ _ i]
  exact t

theorem repeat_mixed_traces (h : G.DegreeDiameter 4 2) (n : G.order = 16) (i : ℕ) :
    trace (G.adjMatrix ^ (i+2) * G.repeatMatrix) +
      trace (G.adjMatrix ^ (i+1) * G.repeatMatrix) =
    16 * 4^i + 3 * trace (G.adjMatrix ^ i * G.repeatMatrix) + trace (G.adjMatrix ^ i) := by
  have reg := regular_of_tight h (by rw [n];decide)
  have t := congrArg (fun M => trace (G.adjMatrix ^ i * (M * G.repeatMatrix)))
    (repeat_identity h n)
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.one_mul,repeat_pairs h n,
    repeat_square h n,Matrix.mul_one,Matrix.mul_smul,← Matrix.mul_assoc,← pow_add,Matrix.trace_add,
    Matrix.trace_smul,regular_total_trace reg,n,smul_eq_mul] at t
  rw [pow_succ _ i]
  exact t

theorem no_sixteen (h : G.DegreeDiameter 4 2) (n : G.order = 16) : False := by
  have t := tight_traces h (by rw [n];decide)
  rw [n] at t
  have p : trace G.repeatMatrix = 0 := by simp [trace,repeat_diag]
  have q := repeat_edge_trace h n
  have card : Fintype.card V = 16 := n
  have a := repeat_walk_traces h n 1
  have b := repeat_walk_traces h n 2
  have c := repeat_walk_traces h n 3
  have e := repeat_mixed_traces h n 0
  have f := repeat_mixed_traces h n 1
  norm_num [trace_one,card] at a b c e f
  have num : trace (G.adjMatrix ^ 5) = 576 := by omega
  have dv := prime_closed_walks 5 (by decide) _ t.1
  rw [num] at dv
  exact (by decide : ¬ 5 ∣ 576) dv

theorem bound_four_two : maximumOrder 4 2 ≤ 15 := by
  have le := strict_moore_two 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases pos : (orders 4 2).Nonempty
  · obtain ⟨V,E,G,v,e,de,h,eq⟩ := maximum_mem pos
    by_contra! n
    exact no_sixteen h (by omega)
  simp [maximumOrder,Set.not_nonempty_iff_eq_empty.mp pos]

end UGraph

end
end Xu
