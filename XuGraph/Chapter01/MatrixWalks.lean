import XuGraph.Chapter01.MatrixDegrees
import XuGraph.Chapter01.Moon
import XuGraph.Chapter01.MooreEquality

namespace Xu.DGraph
open Matrix Finset
variable {V E : Type*} (D : DGraph V E) {x y : V}

abbrev ExactWalk (k : ℕ) (x y : V) := {p : D.DirectedWalk x y // p.length = k}

abbrev FirstStep (k : ℕ) (x y : V) :=
  Σ z, {a : E // D.ends a = (x,z)} × D.ExactWalk k z y

def stripFirst (k : ℕ) (x y : V) : D.ExactWalk (k+1) x y → D.FirstStep k x y := by
  rintro ⟨p,h⟩
  cases p with
  | nil => contradiction
  | cons e s p => exact ⟨_,⟨e,s⟩,p,Nat.succ.inj h⟩

def splitFirst (k : ℕ) (x y : V) : D.ExactWalk (k+1) x y ≃ D.FirstStep k x y where
  toFun := D.stripFirst k x y
  invFun
    | ⟨_,⟨e,s⟩,p,h⟩ => ⟨.cons e s p,congrArg Nat.succ h⟩
  left_inv := by
    rintro ⟨p,h⟩
    cases p with
    | nil => exact (Nat.noConfusion (show 0 = k+1 from h))
    | cons => rfl
  right_inv := by rintro ⟨_,⟨_,_⟩,_,_⟩; rfl

instance zero_walk_subsingleton : Subsingleton (D.ExactWalk 0 x y) where
  allEq := by
    rintro ⟨p,hp⟩ ⟨q,hq⟩
    cases p with
    | cons => contradiction
    | nil => cases q <;> first | contradiction | rfl

variable [Fintype V] [Fintype E]

instance finite_exact (k : ℕ) (x y : V) : Finite (D.ExactWalk k x y) := by
  induction k generalizing x with
  | zero => infer_instance
  | succ k ih =>
    letI : ∀ z, Finite (D.ExactWalk k z y) := ih
    exact Finite.of_equiv _ (D.splitFirst k x y).symm

variable [DecidableEq V]

theorem power_entry (k : ℕ) (x y : V) :
    (D.adjMatrix ^ (k+1)) x y = ∑ z, (D.adjMatrix ^ k) x z * D.adjMatrix z y := by
  rw [pow_succ,mul_apply]

theorem walk_count (k : ℕ) (x y : V) :
    (D.adjMatrix ^ k) x y = Nat.card (D.ExactWalk k x y) := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero,one_apply]
    split
    · subst y
      letI : Nonempty (D.ExactWalk 0 x x) := ⟨.nil _,rfl⟩
      exact Nat.card_unique.symm
    next ne =>
      haveI : IsEmpty (D.ExactWalk 0 x y) :=
        ⟨fun p => ne (p.val.zero_endpoints p.property)⟩
      simp
  | succ k ih =>
    rw [pow_succ',mul_apply,Nat.card_congr (D.splitFirst k x y),FirstStep,Nat.card_sigma]
    refine sum_congr rfl fun z _ => ?_
    rw [Nat.card_prod,ih]
    congr 1
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype,card_filter]
    rfl

theorem pow_pos_iff (k : ℕ) (x y : V) :
    0 < (D.adjMatrix ^ k) x y ↔ ∃ p : D.DirectedWalk x y, p.length = k := by
  rw [D.walk_count,Nat.card_pos_iff]
  exact ⟨fun ⟨⟨p,h⟩,_⟩ => ⟨p,h⟩,fun ⟨p,h⟩ => ⟨⟨p,h⟩,inferInstance⟩⟩

theorem tournament_positive (t : D.Tournament) (s : D.Strong)
    (n : 5 ≤ D.order) {d : ℕ} (hd : D.diameter = d) (x y : V) :
    0 < (D.adjMatrix ^ (d+3)) x y :=
  (D.pow_pos_iff _ _ _).mpr (D.walk_diameter_add_three t s n hd x y)

theorem moore_power_sum {d k : ℕ} (h : D.Moore d k) :
    ∑ i ∈ range (k+1), D.adjMatrix ^ i = Matrix.of (fun _ _ => 1) := by
  ext x y
  obtain ⟨p,⟨_,le⟩,_⟩ := D.moore_path h x y
  rw [Matrix.sum_apply,sum_eq_single_of_mem p.length (mem_range.mpr (Nat.lt_succ_of_le le))]
  · rw [walk_count,of_apply,Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun u v => Subtype.ext (D.moore_walk_unique h u.val v.val
      (u.property.le.trans le) (v.property.le.trans le))⟩,⟨p,rfl⟩⟩
  intro i hi ne
  apply Nat.eq_zero_of_not_pos
  intro pos
  obtain ⟨q,m⟩ := (D.pow_pos_iff _ _ _).mp pos
  exact ne (m.symm.trans (congrArg Chain.length (D.moore_walk_unique h q p
    (m.le.trans (Nat.le_of_lt_succ (mem_range.mp hi))) le)))

theorem moore_zero_diagonal {d k i : ℕ} (h : D.Moore d k)
    (pos : 0 < i) (le : i ≤ k) (x : V) : (D.adjMatrix ^ i) x x = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro m
  obtain ⟨p,e⟩ := (D.pow_pos_iff _ _ _).mp m
  exact (D.moore_no_cycle h p (pos.trans_le e.ge)).not_ge (e.le.trans le)

end Xu.DGraph
