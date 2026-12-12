import XuGraph.Chapter01.Degrees
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Finset
namespace Xu

structure FaceAssignment (E F : Type*) where
  face : E × Bool → F

namespace FaceAssignment

variable {E F : Type*} [Fintype E] [Fintype F] [DecidableEq F] (A : FaceAssignment E F)

def degree (f : F) : ℕ := ∑ side, if A.face side = f then 1 else 0

theorem degree_sum : (∑ f, A.degree f) = 2 * Fintype.card E := by
  unfold degree
  rw [sum_comm]
  simp [mul_comm]

theorem edge_bound (n : ℕ) (euler : n + Fintype.card F = Fintype.card E + 2)
    (short : ∀ f, 3 ≤ A.degree f) : Fintype.card E + 6 ≤ 3 * n := by
  have h := sum_le_sum (s := univ) (fun f _ => short f)
  rw [A.degree_sum, sum_const, card_univ, smul_eq_mul] at h
  omega

theorem bipartite_bound (n : ℕ) (euler : n + Fintype.card F = Fintype.card E + 2)
    (short : ∀ f, 4 ≤ A.degree f) : Fintype.card E + 4 ≤ 2 * n := by
  have h := sum_le_sum (s := univ) (fun f _ => short f)
  rw [A.degree_sum, sum_const, card_univ, smul_eq_mul] at h
  omega

end FaceAssignment
end Xu
