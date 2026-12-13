import XuGraph.Chapter06.ColorCounting
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.Lemmas

namespace Xu
open Polynomial

structure ChromaticShape (p : ℤ[X]) (n e : ℕ) : Prop where
  upper : ∀ i, n < i → p.coeff i = 0
  top : p.coeff n = 1
  next : p.coeff (n-1) = -(e : ℤ)
  constant : p.coeff 0 = 0
  sign : ∀ i, i ≤ n → 0 ≤ (-1 : ℤ)^(n-i) * p.coeff i
  interval : ∀ i j, i ≤ j → j ≤ n → p.coeff i ≠ 0 → p.coeff j ≠ 0

namespace ChromaticShape
variable {n e r : ℕ} {p q : ℤ[X]}

theorem power (h : 0 < n) : ChromaticShape (X ^ n) n 0 := by
  constructor
  · intro i a
    simp [coeff_X_pow,a.ne']
  · simp
  · simp [coeff_X_pow,show n-1 ≠ n by omega]
  · simp [coeff_X_pow,h.ne]
  · intro i _
    by_cases t : i = n <;> simp [coeff_X_pow,t]
  intro i j a b t
  have eq : i = n := by_contra fun u => t (by simp [coeff_X_pow,u])
  rw [show j = n by omega]
  simp

theorem degree_eq (h : ChromaticShape p n e) : p.natDegree = n :=
  natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr h.upper) (by simp [h.top])

theorem monic (h : ChromaticShape p n e) : p.Monic :=
  monic_of_natDegree_le_of_coeff_eq_one n h.degree_eq.le h.top

theorem signed_sub (p q : ℤ[X]) {i : ℕ} (h : i < n) :
    (-1 : ℤ)^(n-i) * (p-q).coeff i =
      (-1 : ℤ)^(n-i) * p.coeff i + (-1 : ℤ)^(n-1-i) * q.coeff i := by
  rw [coeff_sub,show n-i = n-1-i+1 by omega,pow_succ]
  ring

theorem no_cancel (a : ChromaticShape p n e) (b : ChromaticShape q (n-1) r)
    {i : ℕ} (h : i < n) (z : (p-q).coeff i = 0) :
    p.coeff i = 0 ∧ q.coeff i = 0 := by
  have u := signed_sub p q h
  rw [z,mul_zero] at u
  have f := a.sign i h.le
  have g := b.sign i (by omega)
  exact ⟨(mul_eq_zero.mp (show (-1 : ℤ)^(n-i)*p.coeff i = 0 by omega)).resolve_left (by simp),
    (mul_eq_zero.mp (show (-1 : ℤ)^(n-1-i)*q.coeff i = 0 by omega)).resolve_left (by simp)⟩

theorem sub (a : ChromaticShape p n e) (b : ChromaticShape q (n-1) r) (h : 0 < n) :
    ChromaticShape (p - q) n (e+1) := by
  have t : (p-q).coeff n = 1 := by rw [coeff_sub,a.top,b.upper n (by omega),sub_zero]
  refine ⟨?_,t,?_,?_,?_,?_⟩
  · intro i l
    rw [coeff_sub,a.upper i l,b.upper i (by omega),sub_zero]
  · rw [coeff_sub,a.next,b.top]
    push_cast
    ring
  · rw [coeff_sub,a.constant,b.constant,sub_zero]
  · intro i l
    rcases l.eq_or_lt with rfl|u
    · rw [t,Nat.sub_self,pow_zero,one_mul]
      decide
    rw [signed_sub p q u]
    exact add_nonneg (a.sign _ l) (b.sign _ (by omega))
  intro i j le l k z
  have lt : j < n := lt_of_le_of_ne l (by rintro rfl;rw [t] at z;contradiction)
  obtain ⟨p0,q0⟩ := a.no_cancel b lt z
  have pi : p.coeff i = 0 := by_contra fun u => a.interval _ _ le l u p0
  have qi : q.coeff i = 0 := by_contra fun u => b.interval _ _ le (by omega) u q0
  exact k (by rw [coeff_sub,pi,qi,sub_zero])

end ChromaticShape

namespace UGraph

def CountsColors {V E : Type*} (G : UGraph V E) (p : ℤ[X]) :=
  ∀ k : ℕ, p.eval (k : ℤ) = (G.colorCount k : ℤ)

variable {V E : Type*} {G : UGraph V E} {p q : ℤ[X]}

theorem CountsColors.unique (a : G.CountsColors p) (b : G.CountsColors q) : p = q := by
  apply eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℤ))).mono ?_
  rintro _ ⟨k,rfl⟩
  exact (a k).trans (b k).symm

theorem CountsColors.erase_contract [Finite V] {x y : V} {e : E} {n : x ≠ y}
    {h : G.ends e = s(x,y)} (a : (G.deletedEdge e).CountsColors p)
    (b : (G.contractEdge e n h).CountsColors q) : G.CountsColors (p-q) := by
  intro k
  rw [eval_sub,a k,b k,colorCount_deletion_contraction n h k,Nat.cast_add,add_sub_cancel_right]

end UGraph
end Xu
