import XuGraph.Chapter07.Circulant
import Mathlib.Data.ZMod.Basic

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace Circulant
attribute [local instance] Fin.instCommRing
variable [NeZero n] {S : Finset (Fin n)} {x y : Fin n}

def divisor (S : Finset (Fin n)) := n.gcd (S.gcd Fin.val)

theorem shift_path (a : Fin n) (h : (directed S).Reaches x y) :
    (directed S).Reaches (a+x) (a+y) :=
  Relation.ReflTransGen.lift (a+·) (fun i j => (translate S a i j).mp) h

theorem path_add (a : (directed S).Reaches 0 x) (b : (directed S).Reaches 0 y) :
    (directed S).Reaches 0 (x+y) := by
  have t := shift_path x b
  rw [add_zero] at t
  exact a.trans t

theorem reaches_cast_mul (a : (directed S).Reaches 0 x) (k : ℕ) :
    (directed S).Reaches 0 (x*(k : Fin n)) := by
  induction k with
  | zero => rw [Nat.cast_zero,mul_zero];exact .refl
  | succ k ih =>
    rw [Nat.cast_succ,mul_add,mul_one]
    exact path_add ih a

theorem path_neg (a : (directed S).Reaches 0 x) : (directed S).Reaches 0 (-x) := by
  have k : ((n-1 : ℕ) : Fin n) + 1 = 0 := by
    rw [← Nat.cast_succ,show (n-1).succ = n from by have := NeZero.pos n;omega,Fin.natCast_self]
  have e := congrArg (x * ·) k
  dsimp only at e
  rw [mul_add,mul_one,mul_zero] at e
  rw [← eq_neg_of_add_eq_zero_left e]
  exact reaches_cast_mul a _

theorem path_mod {a b : ℕ} (r : (directed S).Reaches 0 (a : Fin n))
    (s : (directed S).Reaches 0 (b : Fin n)) : (directed S).Reaches 0 (↑(a%b) : Fin n) := by
  have e := congrArg (Nat.cast : ℕ → Fin n) (Nat.mod_add_div a b)
  rw [Nat.cast_add,Nat.cast_mul] at e
  rw [(eq_sub_of_add_eq e),sub_eq_add_neg]
  exact path_add r (path_neg (reaches_cast_mul s _))

theorem divisor_reachable (S : Finset (Fin n)) :
    (directed S).Reaches 0 ((divisor S : ℕ) : Fin n) := by
  have w : (directed S).Reaches 0 (n : Fin n) := by rw [Fin.natCast_self];exact .refl
  have e : ∃ d : ℕ, 0 < d ∧ (directed S).Reaches 0 (d : Fin n) := ⟨n,NeZero.pos n,w⟩
  obtain ⟨p,t⟩ := Nat.find_spec e
  have f (a : ℕ) (r : (directed S).Reaches 0 (a : Fin n)) : Nat.find e ∣ a := by
    apply Nat.dvd_of_mod_eq_zero
    by_contra z
    exact Nat.find_min e (Nat.mod_lt a p) ⟨Nat.pos_of_ne_zero z,path_mod r t⟩
  have h : Nat.find e ∣ divisor S := by
    refine Nat.dvd_gcd (f _ w) (Finset.dvd_gcd fun s hs => f _ ?_)
    rw [Fin.cast_val_eq_self]
    exact .single ((arc _ _ _).mpr (by simpa using hs))
  obtain ⟨k,hk⟩ := h
  rw [hk,Nat.cast_mul]
  exact reaches_cast_mul t _

theorem divides_of_reaches (p : (directed S).Reaches 0 x) : divisor S ∣ x.val := by
  have d : divisor S ∣ n := Nat.gcd_dvd_left _ _
  induction p with
  | refl => exact dvd_zero _
  | @tail a b _ t ih =>
    have i : divisor S ∣ (b-a).val := dvd_trans (Nat.gcd_dvd_right _ _)
      (Finset.gcd_dvd ((arc _ _ _).mp t))
    have e := (Nat.dvd_mod_iff d).mpr (dvd_add i ih)
    rw [← Fin.val_add (b-a) a,sub_add_cancel] at e
    exact e

theorem reaches_iff (S : Finset (Fin n)) (x y : Fin n) :
    (directed S).Reaches x y ↔ divisor S ∣ (y-x).val := by
  constructor
  · intro h
    have r := shift_path (-x) h
    rw [neg_add_cancel,add_comm,← sub_eq_add_neg] at r
    exact divides_of_reaches r
  rintro ⟨k,h⟩
  have e := congrArg (Nat.cast : ℕ → Fin n) h
  rw [Fin.cast_val_eq_self,Nat.cast_mul] at e
  have r := shift_path x (reaches_cast_mul (divisor_reachable S) k)
  rw [← e,add_zero,add_sub_cancel] at r
  exact r

theorem strong_iff_gcd (S : Finset (Fin n)) :
    (directed S).Strong ↔ divisor S = 1 := by
  constructor
  · intro h
    have e := divides_of_reaches (h 0 1)
    rw [Fin.val_one',Nat.dvd_mod_iff (show divisor S ∣ n from Nat.gcd_dvd_left _ _)] at e
    exact Nat.eq_one_of_dvd_one e
  intro h i j
  rw [reaches_iff,h]
  exact one_dvd _

end Circulant

end
end Xu
