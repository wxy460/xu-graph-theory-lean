import XuGraph.Chapter06.DegreeTies

namespace Xu.UGraph
namespace DegreeRace
open Finset
open scoped Classical
variable {V E : Type*} [Fintype E] [DecidableEq E] {A S T : Finset E}
  {U W : Finset (Finset E)} {a b d n q r t L : ℕ}

def threshold (L : ℕ) := 64*L*(2*(64*L)^3*L+2*L+1)

structure Large (n L r : ℕ) : Prop where
  pos : 0 < L
  big : 2*(64*L)^3*L+2*L+1 ≤ r
  lower : 64*L*r ≤ n
  upper : n < 64*L*(r+1)

theorem large (p : 0 < L) (h : threshold L ≤ n) : Large n L (n/(64*L)) := by
  have b : 0 < 64*L := by omega
  refine ⟨p,(Nat.le_div_iff_mul_le b).mpr ?_,Nat.mul_div_le _ _,?_⟩
  · rwa [mul_comm]
  rw [mul_comm,add_mul,one_mul]
  exact Nat.lt_div_mul_add b

def limit (n r : ℕ) := n/2+r+r+r

namespace Large

theorem size (a : Large n L r) : 2*L+1 ≤ r :=
  le_trans (by omega) a.big

theorem slim (a : Large n L r) : 64*r ≤ n :=
  (show 64*r ≤ 64*L*r by have := a.pos; nlinarith).trans a.lower

theorem room (a : Large n L r) (l : t < 2*L) :
    limit n r+t < n ∧ (4*L-1)*(limit n r+t+1) ≤ 4*L*(n-(limit n r+t)) := by
  have u := a.size
  have v := a.slim
  have w := a.lower
  have m := a.pos
  unfold limit
  have f : n/2+r+r+r+t < n := by omega
  have e := Nat.sub_add_cancel f.le
  have g : 2*(n/2+r+r+r+t+1) ≤ n+8*r := by omega
  have l₁ := Nat.mul_le_mul_left (4*L) g
  have l₂ : 32*L*r ≤ n/2 := by rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]; nlinarith only [w]
  have y : 4*L-1+1 = 4*L := by omega
  refine ⟨f,?_⟩
  have j := congrArg (fun s => s*(n/2+r+r+r+t+1)) y
  have k := congrArg (fun s => 4*L*s) e
  nlinarith only [l₁,l₂,j,k,Nat.zero_le (r+r+r+t+1),Nat.zero_le L]

theorem drops (a : Large n L r) :
    (64*L+1)*(n-(n/2+r)) ≤ (64*L)*(n/2+r+1) := by
  have d := a.slim
  have b := a.upper
  have c := a.size
  have p : n/2+r ≤ n := by omega
  have z : n-(n/2+r)+r+r ≤ n/2+r+1 := by omega
  have m := Nat.mul_le_mul_left (64*L) z
  have v : n ≤ 64*L*(r+r) :=
    b.le.trans (Nat.mul_le_mul_left _ (by omega))
  nlinarith [Nat.sub_le n (n/2+r)]

theorem enough (a : Large n L r) : L*(n+1)*(64*L)^2 ≤ r^2 := by
  have p := a.size
  have v : n+1 ≤ 64*L*(2*r) :=
    (Nat.succ_le_of_lt a.upper).trans (Nat.mul_le_mul_left _ (by omega))
  have q : 2*(64*L)^3*L ≤ r := le_trans (by omega) a.big
  calc
    L*(n+1)*(64*L)^2 ≤ L*(64*L*(2*r))*(64*L)^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ v)
    _ = (2*(64*L)^3*L)*r := by ring
    _ ≤ r^2 := by rw [sq]; exact Nat.mul_le_mul_right _ q

theorem rare (a : Large n L r) (c : A.card = n) :
    L*(n+1)*(high A (limit n r)).card ≤ Fintype.card (Finset E) := by
  have u := a.size
  have d := a.drops
  rw [← c] at d
  have h := quadratic_tail (A := A) d r
  rw [c] at h
  have p := a.pos
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (64*L)^2 by positivity)
  calc
    (64*L)^2 * (L*(n+1)*(high A (limit n r)).card) =
      (L*(n+1)*(64*L)^2) * (high A (limit n r)).card := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ a.enough).trans h

end Large

end DegreeRace

end Xu.UGraph
