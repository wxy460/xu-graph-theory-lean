import XuGraph.Chapter06.MovedEdges
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators

namespace Xu.UGraph
namespace DegreeRace
open Finset Equiv
open scoped Classical
variable {V E : Type*} [Fintype E] [DecidableEq E] {p : Perm E}
  {A S T : Finset E} {U W : Finset (Finset E)} {m n L q : ℕ}

theorem supports (B : Finset (Perm E)) (h : ∀ p ∈ B, (moved p).card = m) :
    B.card ≤ (Fintype.card E * Fintype.card E)^m := by
  let index (p : B) : Fin m ≃ ↥(moved p.val) :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans (h p.val p.property))).symm
  let f (p : B) (i : Fin m) := ((index p i).val,p.val (index p i).val)
  have a (p q : B) (e : f p = f q) (x : E) (d : p.val x ≠ x) : p.val x = q.val x := by
    obtain ⟨i,u⟩ := (index p).surjective ⟨x,mem_moved.mpr d⟩
    have j := Prod.mk.inj (congrFun e i : f p i = f q i)
    have l : p.val (index p i).val = q.val (index p i).val :=
      j.2.trans (congrArg q.val j.1.symm)
    rwa [u] at l
  have t : Function.Injective f := by
    intro p q e
    apply Subtype.ext
    apply Perm.ext
    intro x
    by_cases d : p.val x = x
    · by_cases j : q.val x = x
      · exact d.trans j.symm
      exact (a q p e.symm x j).symm
    exact a p q e x d
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective f t

theorem fourth (h : 16 ≤ q) : q^4 ≤ 2^q := by
  induction q, h using Nat.le_induction with
  | base => decide
  | succ q h ih =>
    rw [pow_succ 2 q]
    have z := Nat.pow_le_pow_left (show (q+1)*16 ≤ q*17 by omega) 4
    rw [mul_pow,mul_pow] at z
    have u := Nat.mul_le_mul_right 83521 ih
    have r : (17:ℕ)^4 = 83521 := by decide
    rw [r] at z
    norm_num at z
    omega

theorem covers (b : 512*L+16 ≤ q) (x : n ≤ 8*q) : L*n*(n*n) ≤ 2^q := by
  refine le_trans ?_ (fourth (by omega))
  calc
    _ ≤ L*(8*q)*(8*q*(8*q)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left L x) (Nat.mul_le_mul x x)
    _ = (512*L)*q^3 := by ring
    _ ≤ q*q^3 := Nat.mul_le_mul_right _ (by omega)
    _ = q^4 := by ring

theorem suppress (b : 512*L+16 ≤ q) (x : n ≤ 8*q) (u : 0 < m) :
    L*n*(n*n)^m ≤ 2^(q*m) := by
  rw [pow_mul]
  have r := Nat.pow_le_pow_left (covers b x) m
  rw [mul_pow] at r
  refine le_trans (Nat.mul_le_mul_right _ ?_) r
  rcases eq_zero_or_pos (L*n) with z|p
  · rw [z]; exact Nat.zero_le _
  simpa using (Nat.pow_le_pow_right p u)

end DegreeRace

end Xu.UGraph
