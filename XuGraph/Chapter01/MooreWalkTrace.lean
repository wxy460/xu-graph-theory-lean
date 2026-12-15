import XuGraph.Chapter01.MooreLayerBound
import Mathlib.LinearAlgebra.Matrix.Charpoly.FiniteField

namespace Xu
open Finset Matrix
open scoped Classical
noncomputable section
namespace UGraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
  {G : UGraph V E} {d k : ℕ}

theorem prime_closed_walks (p : ℕ) (hp : p.Prime) (A : Matrix V V ℕ)
    (h : A.trace = 0) : p ∣ (A ^ p).trace := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.natCast_eq_zero_iff]
  change (Nat.castRingHom (ZMod p)) (trace (A ^ p)) = 0
  rw [AddMonoidHom.map_trace,Matrix.map_pow,ZMod.trace_pow_card,
    ← AddMonoidHom.map_trace,h,map_zero,zero_pow hp.ne_zero]

def allPairs (V : Type*) : Matrix V V ℕ := of fun _ _ => 1

theorem regular_row_power (reg : G.Regular d) (i : ℕ) (x : V) :
    ∑ y, (G.adjMatrix ^ i) x y = d ^ i := by
  induction i with
  | zero => simp [Matrix.one_apply]
  | succ i ih =>
    simp only [pow_succ,Matrix.mul_apply]
    rw [sum_comm]
    simp_rw [← mul_sum,G.adj_row,show ∀ y, G.degree y = d from reg]
    rw [← sum_mul,ih]

theorem regular_total_trace (reg : G.Regular d) (i : ℕ) :
    (G.adjMatrix ^ i * allPairs V).trace = G.order * d^i := by
  simp [Matrix.trace,Matrix.mul_apply,allPairs,regular_row_power reg,order]

theorem square_diagonal (h : G.DegreeDiameter d k)
    (large : 1+(d-1) * (∑ i ∈ range k, (d-1)^i) < G.order) (x : V) :
    (G.adjMatrix ^ 2) x x = d := by
  rw [pow_two,mul_apply,← (tight_row h large x).1,← adj_row]
  apply sum_congr rfl
  intro y _
  rw [adjMatrix_symm _ y x]
  have le := (tight_row h large x).2.2 y
  rcases (show G.adjMatrix x y = 0 ∨ G.adjMatrix x y = 1 by omega) with t|t <;> simp [t]

theorem tight_traces (h : G.DegreeDiameter d k)
    (large : 1+(d-1) * (∑ i ∈ range k, (d-1)^i) < G.order) :
    G.adjMatrix.trace = 0 ∧ (G.adjMatrix ^ 2).trace = G.order * d := by
  have diag (x : V) := (tight_row h large x).2.1
  have two := square_diagonal h large
  simp [trace,diag,two,order]

theorem square_positive {A : Matrix V V ℕ} {x y z : V} (xy : 0 < A x y) (yz : 0 < A y z) :
    1 ≤ (A^2) x z := by
  rw [pow_two,mul_apply]
  exact (Nat.mul_pos xy yz).trans_le (single_le_sum (f := fun j => A x j * A j z) (fun _ _ => Nat.zero_le _) (mem_univ y))

end UGraph

end
end Xu
