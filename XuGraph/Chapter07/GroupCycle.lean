import XuGraph.Chapter07.GroupShift

namespace Xu
open Finset SemidirectProduct
open scoped Classical
noncomputable section

namespace Cayley.Twist
variable {A B C : Type*} [Group A] [Group B] [Group C] {n : ℕ}

open Direct Multiplicative
open scoped Fin.NatCast
variable [NeZero n]

def rotation (n : ℕ) [NeZero n] : Z n →* MulAut (Fin n → Z 2) :=
  shifts ofAdd.symm

theorem position (i j : Fin n) : rotation n (ofAdd i) (axis j) = axis (i+j) :=
  shift_axis ofAdd.symm (ofAdd i) (ofAdd j)

theorem first_axis (i : Fin n) : rotation n (ofAdd i) (axis 0) = axis i := by
  rw [position, add_zero]

theorem rotated (i : Fin n) (x : Fin n → Z 2) (j : Fin n) :
    rotation n (ofAdd i) x j = x (j-i) := by
  change x (-i+j) = x (j-i)
  rw [sub_eq_add_neg, add_comm]

theorem coordinate_orbit :
    orbit (rotation n) (axis 0) = (binaryCube n).steps.carrier := by
  rw [vectors]
  exact orbit_axis (ofAdd.symm : Z n ≃ Fin n)

theorem faithful_shift : Function.Injective (rotation n) := by
  intro b c h
  have t := congrArg (fun g : MulAut (Fin n → Z 2) => g (axis 0)) h
  change rotation n (ofAdd b.toAdd) (axis 0) = rotation n (ofAdd c.toAdd) (axis 0) at t
  rw [first_axis, first_axis] at t
  exact ofAdd.symm.injective (distinct t)

def printed (b : Z n) : MulAut (Fin n → Z 2) := rotation n (ofAdd b.toAdd.rev)

theorem printed_axis (i : Fin n) : printed (ofAdd i) (axis 0) = axis i.rev := first_axis i.rev

theorem rev_zero : (0 : Fin n).rev = -1 := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ k =>
    rw [Fin.rev_zero]
    exact eq_neg_of_add_eq_zero_left (Fin.last_add_one k)

theorem rev_index (i : Fin n) : i.rev = -1 - i := by
  have r := Fin.rev_add 0 i
  rw [zero_add, rev_zero] at r
  exact r

theorem printed_power (i : Fin n) :
    printed (ofAdd i) = printed (1 : Z n) ^ (i.val+1) := by
  change rotation n (ofAdd i.rev) = (rotation n (ofAdd (0 : Fin n).rev)) ^ (i.val+1)
  rw [← map_pow, rev_index, rev_zero, pow_succ]
  have neg_pow (k : ℕ) : (ofAdd (-1 : Fin n)) ^ k = ofAdd (-(k : Fin n)) := by
    induction k with
    | zero => simp
    | succ k h =>
      rw [pow_succ, h]
      change ofAdd (-(k : Fin n) + -1) = ofAdd _
      rw [Nat.cast_succ, neg_add]
  rw [neg_pow, Fin.cast_val_eq_self]
  congr 1
  change ofAdd (-1-i) = ofAdd (-i + -1)
  rw [sub_eq_add_neg, add_comm]

theorem table_range : Set.range (fun b : Z n => printed b (axis 0)) = Set.range axis := by
  ext a
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨b.toAdd.rev,(printed_axis b.toAdd).symm⟩
  rintro ⟨i,rfl⟩
  exact ⟨ofAdd i.rev,(printed_axis _).trans (congrArg axis (Fin.rev_rev _))⟩

theorem printed_moves_zero (hn : 2 ≤ n) :
    printed (1 : Z n) (axis 0) ≠ axis 0 := by
  rw [show (1 : Z n) = ofAdd (0 : Fin n) from rfl,printed_axis]
  intro h
  have e := congrArg Fin.val (distinct h)
  rw [Fin.val_rev, Fin.val_zero] at e
  omega

theorem printed_fails (hn : 2 ≤ n) : ¬ Homomorphism (printed (n := n)) := by
  intro h
  exact printed_moves_zero hn (by rw [hom_one h, MulAut.one_apply])

theorem printed_iff : Homomorphism (printed (n := n)) ↔ n = 1 := by
  constructor
  · intro h
    have r := NeZero.pos n
    by_contra e
    exact printed_fails (by omega) h
  rintro rfl b c
  have t (x : Z 1) : printed x = 1 := by
    unfold printed
    rw [Subsingleton.elim (ofAdd _) (1 : Z 1), map_one]
  rw [t, t, t, one_mul]

theorem corrected :
    Homomorphism (rotation n) ∧ orbit (rotation n) (axis 0) = Set.range axis ∧
    Subgroup.closure (orbit (rotation n) (axis 0)) = ⊤ := by
  have r : orbit (rotation n) (axis 0) = Set.range axis :=
    orbit_axis (ofAdd.symm : Z n ≃ Fin n)
  exact ⟨preserves _,r, by rw [r]; exact axis_closure⟩

end Cayley.Twist

end
end Xu
