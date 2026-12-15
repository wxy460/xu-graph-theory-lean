import XuGraph.Chapter01.MooreWalkTrace
import XuGraph.Chapter01.Kings

namespace Xu
open Finset Matrix
open scoped Classical
noncomputable section
namespace UGraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
  {G : UGraph V E} {d k : ℕ}

theorem nonedge_within_three (h : G.diameter ≤ (3 : ℕ)) {x y : V} (ne : x ≠ y)
    (z : G.adjMatrix x y = 0) : 1 ≤ (G.adjMatrix ^ 3 + G.adjMatrix ^ 2) x y := by
  rw [Matrix.add_apply]
  obtain ⟨p,le⟩ := Chain.distance_le_iff.mp (Chain.diameter_le.mp h x y)
  cases p with
  | nil => exact (ne rfl).elim
  | @cons _ a _ e ea q =>
    have lq : q.length ≤ 2 := Nat.le_of_succ_le_succ le
    have t := Chain.distance_le_iff.mpr ⟨q,lq⟩
    rw [Nat.cast_ofNat] at t
    have xa := (G.adj_pos x a).mpr ⟨e,ea⟩
    rcases Chain.distance_two.mp t with rfl|ay|⟨b,ab,by'⟩
    · omega
    · exact (square_positive xa ((G.adj_pos _ _).mpr ay)).trans (Nat.le_add_left _ _)
    rw [pow_succ' _ 2,mul_apply]
    have sb := square_positive ((G.adj_pos _ _).mpr ab) ((G.adj_pos _ _).mpr by')
    exact (Nat.mul_pos xa sb).trans_le ((single_le_sum
      (f := fun j => G.adjMatrix x j * (G.adjMatrix ^ 2) j y)
      (fun _ _ => Nat.zero_le _) (mem_univ a)).trans (Nat.le_add_right _ _))

theorem adjacent_backtracks (reg : G.Regular 3) {x y : V} (h : G.adjMatrix x y = 1) :
    5 ≤ (G.adjMatrix ^ 3) x y := by
  let f (z : V) := G.adjMatrix x z + if z = y then 2 else 0
  have low (z : V) (_ : z ∈ univ) : f z ≤ G.adjMatrix x z * (G.adjMatrix ^ 2) z y := by
    unfold f
    split
    next e =>
      subst z
      rw [h,one_mul]
      exact (reg y).symm.le.trans (G.diagonal_two y)
    rw [add_zero]
    by_cases a : G.adjMatrix x z = 0
    · simp [a]
    have b : 0 < G.adjMatrix z x := by rw [G.adjMatrix_symm]; omega
    exact Nat.le_mul_of_pos_right _ (square_positive b h.ge)
  have s : ∑ z, f z = 5 := by simp [f,sum_add_distrib,adj_row,reg x]
  rw [pow_succ' _ 2,mul_apply,← s]
  exact sum_le_sum low

theorem cubic_moore_identity (h : G.DegreeDiameter 3 3) (n : G.order = 22) :
    G.adjMatrix ^ 3 + G.adjMatrix ^ 2 =
      allPairs V + (4:ℕ) • G.adjMatrix + (2:ℕ) • (1 : Matrix V V ℕ) := by
  have big : 1 + (3-1) * (∑ i ∈ range 3, (3-1)^i) < G.order := by rw [n];decide
  have reg := regular_of_tight h big
  let A := G.adjMatrix
  let B := allPairs V + (4:ℕ) • A + (2:ℕ) • (1 : Matrix V V ℕ)
  have low (x y : V) (_ : y ∈ univ) : B x y ≤ (A^3 + A^2) x y := by
    simp only [B,allPairs,of_apply,Matrix.add_apply,Matrix.smul_apply,one_apply,smul_eq_mul,A]
    split
    next e =>
      subst y
      rw [(tight_row h big x).2.1,square_diagonal h big]
      omega
    next e =>
      have cap := (tight_row h big x).2.2 y
      rcases (show G.adjMatrix x y = 0 ∨ G.adjMatrix x y = 1 by omega) with z|z
      · have p := nonedge_within_three h.2 e z
        rw [Matrix.add_apply] at p
        omega
      have p := adjacent_backtracks reg z
      omega
  ext x y
  have same : ∑ z, B x z = ∑ z, (A^3 + A^2) x z := by
    change Fintype.card V = 22 at n
    simp only [B,A,allPairs,Matrix.of_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      sum_add_distrib,← mul_sum,adj_row,reg x,regular_row_power reg,Matrix.one_apply]
    simp [n]
  exact ((sum_eq_sum_iff_of_le (low x)).mp same y (mem_univ y)).symm

end UGraph

end
end Xu
