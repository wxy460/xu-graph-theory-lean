import XuGraph.Chapter01.MooreWalkTrace

namespace Xu
open Finset Matrix
open scoped Classical
noncomputable section
namespace UGraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
  {G : UGraph V E} {d k : ℕ}

def repeatMatrix (G : UGraph V E) : Matrix V V ℕ :=
  of fun x y => if x = y then 0 else (G.adjMatrix ^ 2 + G.adjMatrix) x y - 1

theorem repeat_diag (x : V) : G.repeatMatrix x x = 0 := by simp [repeatMatrix]

theorem repeat_symm (x y : V) : G.repeatMatrix x y = G.repeatMatrix y x := by
  have t : (G.adjMatrix ^ 2) x y = (G.adjMatrix ^ 2) y x := by
    rw [pow_two,mul_apply,mul_apply]
    exact sum_congr rfl fun i _ => by
      rw [G.adjMatrix_symm x i,G.adjMatrix_symm i y,mul_comm]
  simp only [repeatMatrix,of_apply,Matrix.add_apply,t,G.adjMatrix_symm x y,eq_comm (a := x) (b := y)]

theorem repeat_identity (h : G.DegreeDiameter 4 2) (n : G.order = 16) :
    G.adjMatrix ^ 2 + G.adjMatrix =
    allPairs V + (3:ℕ) • (1 : Matrix V V ℕ) + G.repeatMatrix := by
  ext x y
  simp only [Matrix.add_apply,allPairs,of_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  split
  next e =>
    subst y
    have large : 1 + (4-1) * (∑ i ∈ range 2, (4-1)^i) < G.order := by rw [n]; decide
    rw [repeat_diag,square_diagonal h large,(tight_row h large x).2.1]
    decide
  next ne =>
    have le := G.two_steps_pos h.2 ne
    rw [Matrix.add_apply] at le
    rw [repeatMatrix,of_apply,if_neg ne,Matrix.add_apply]
    omega

theorem repeat_row (h : G.DegreeDiameter 4 2) (n : G.order = 16) (x : V) :
    ∑ y, G.repeatMatrix x y = 1 := by
  have reg := regular_of_tight h (by rw [n];decide)
  have t := congrArg (fun M : Matrix V V ℕ => ∑ y, M x y) (repeat_identity h n)
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,allPairs,of_apply,
    sum_add_distrib,← mul_sum,adj_row,reg x,regular_row_power reg] at t
  change Fintype.card V = 16 at n
  simp [n] at t
  omega

theorem repeat_unique (h : G.DegreeDiameter 4 2) (n : G.order = 16) {x y z : V}
    (a : G.repeatMatrix x y ≠ 0) (b : G.repeatMatrix x z ≠ 0) : y = z := by
  by_contra ne
  have le := sum_le_sum_of_subset (f := G.repeatMatrix x) (subset_univ ({y,z} : Finset V))
  rw [sum_pair ne,repeat_row h n] at le
  omega

theorem repeat_square (h : G.DegreeDiameter 4 2) (n : G.order = 16) :
    G.repeatMatrix * G.repeatMatrix = 1 := by
  ext x y
  rw [mul_apply,one_apply]
  split
  next eq =>
    subst y
    rw [← repeat_row h n x]
    apply sum_congr rfl
    intro z _
    rw [repeat_symm z x]
    have le := single_le_sum (f := G.repeatMatrix x) (fun _ _ => Nat.zero_le _) (mem_univ z)
    rw [repeat_row h n] at le
    rcases (show G.repeatMatrix x z = 0 ∨ G.repeatMatrix x z = 1 by omega) with t|t <;> simp [t]
  next ne =>
    apply sum_eq_zero
    intro z _
    rw [repeat_symm x z]
    by_cases a : G.repeatMatrix z x = 0
    · rw [a,zero_mul]
    rw [show G.repeatMatrix z y = 0 from by_contra fun b => ne (repeat_unique h n a b),mul_zero]

theorem repeat_edge_zero (h : G.DegreeDiameter 4 2) (n : G.order = 16) (x y : V) :
    G.adjMatrix x y * G.repeatMatrix x y = 0 := by
  by_cases b : G.repeatMatrix x y = 0
  · rw [b,mul_zero]
  by_cases a : G.adjMatrix x y = 0
  · rw [a,zero_mul]
  have large : 1 + (4-1) * (∑ i ∈ range 2, (4-1)^i) < G.order := by rw [n];decide
  have xy : x ≠ y := by rintro rfl;exact b (repeat_diag x)
  have two : (G.adjMatrix ^ 2) x y ≠ 0 := by
    have le := (tight_row h large x).2.2 y
    rw [repeatMatrix,of_apply,if_neg xy,Matrix.add_apply] at b
    omega
  rw [pow_two,mul_apply] at two
  obtain ⟨z,_,t⟩ := exists_ne_zero_of_sum_ne_zero two
  obtain ⟨xz,zy⟩ := mul_ne_zero_iff.mp t
  have nxz : x ≠ z := by rintro rfl;exact xz (tight_row h large x).2.1
  have nyz : y ≠ z := by rintro rfl;exact zy (tight_row h large y).2.1
  have yz : 0 < G.adjMatrix y z := by rw [G.adjMatrix_symm];omega
  have s := square_positive (Nat.pos_of_ne_zero a) yz
  exfalso
  apply nyz
  apply repeat_unique h n b
  rw [repeatMatrix,of_apply,if_neg nxz,Matrix.add_apply]
  omega

theorem repeat_edge_trace (h : G.DegreeDiameter 4 2) (n : G.order = 16) :
    trace (G.adjMatrix * G.repeatMatrix) = 0 := by
  unfold trace
  apply sum_eq_zero
  intro x _
  rw [diag_apply,mul_apply]
  exact sum_eq_zero fun y _ => by rw [repeat_symm y x,repeat_edge_zero h n]

theorem repeat_pairs (h : G.DegreeDiameter 4 2) (n : G.order = 16) :
    allPairs V * G.repeatMatrix = allPairs V := by
  ext x y
  simp only [mul_apply,allPairs,of_apply,one_mul]
  simp_rw [repeat_symm _ y]
  exact repeat_row h n y

end UGraph

end
end Xu
