import XuGraph.Chapter01.PrimitiveWalks
import XuGraph.Chapter01.Isomorphisms
import Mathlib.Data.Real.Basic

namespace Xu.Matrices
open Matrix Finset

variable {V W E : Type*}

def Nonnegative (A : Matrix V W ℝ) := ∀ x y, 0 ≤ A x y

def Positive (A : Matrix V W ℝ) := ∀ x y, 0 < A x y

def Binary (A : Matrix V W ℝ) := ∀ x y, A x y = 0 ∨ A x y = 1

def Matches (A : Matrix V V ℝ) (D : DGraph V E) := ∀ x y, 0 < A x y ↔ D.Arc x y

variable (A : Matrix V V ℝ)

def associated [Nonempty V] : DGraph V {p : V × V // 0 < A p.1 p.2} :=
  ⟨inferInstance,Subtype.val⟩

theorem associated_matches [Nonempty V] : Matches A (associated A) := by
  intro x y
  constructor
  · exact fun m => ⟨⟨(x,y),m⟩,rfl⟩
  rintro ⟨⟨⟨u,v⟩,h⟩,e⟩
  change (u,v) = (x,y) at e
  cases e
  exact h

theorem associated_injective [Nonempty V] : Function.Injective (associated A).ends :=
  Subtype.val_injective

theorem binary_nonnegative (h : Binary A) : Nonnegative A := by
  intro x y
  rcases h x y with e | e <;> simp [e]

variable [Fintype V] [DecidableEq V]

def Primitive := Nonnegative A ∧ ∃ k : ℕ, 0 < k ∧ Positive (A^k)

noncomputable def exponent := sInf {k : ℕ | 0 < k ∧ Positive (A^k)}

theorem nonnegative_power (h : Nonnegative A) (k : ℕ) : Nonnegative (A^k) := by
  induction k with
  | zero =>
    intro x y
    rw [pow_zero,one_apply]
    split <;> simp
  | succ k ih =>
    intro x y
    rw [pow_succ',mul_apply]
    exact sum_nonneg fun j _ => mul_nonneg (h x j) (ih j y)

theorem power_walk (h : Nonnegative A) {D : DGraph V E} (m : Matches A D)
    (k : ℕ) (x y : V) : 0 < (A^k) x y ↔ D.WalkAt x y k := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero,one_apply,D.walk_zero_iff]
    split <;> simp_all
  | succ k ih =>
    rw [pow_succ',mul_apply,D.walk_succ]
    have nn (i) (_ : i ∈ (univ : Finset V)) : 0 ≤ A x i * (A^k) i y :=
      mul_nonneg (h x i) (nonnegative_power A h k i y)
    constructor
    · intro pos
      obtain ⟨i,_,nz⟩ := exists_ne_zero_of_sum_ne_zero pos.ne'
      obtain ⟨a,b⟩ := mul_ne_zero_iff.mp nz
      exact ⟨i,(m x i).mp ((h x i).lt_of_ne a.symm),
        (ih i).mp ((nonnegative_power A h k i y).lt_of_ne b.symm)⟩
    rintro ⟨i,a,b⟩
    exact sum_pos' nn ⟨i,mem_univ _,mul_pos ((m x i).mpr a) ((ih i).mpr b)⟩

theorem positive_iff (h : Nonnegative A) {D : DGraph V E} (m : Matches A D) (k : ℕ) :
    Positive (A^k) ↔ D.AllAt k :=
  forall_congr' fun x => forall_congr' fun y => power_walk A h m k x y

theorem primitive_iff (h : Nonnegative A) {D : DGraph V E} (m : Matches A D) :
    Primitive A ↔ D.Primitive := by
  simp only [Primitive,h,true_and,DGraph.Primitive,positive_iff A h m]

theorem exponent_eq (h : Nonnegative A) {D : DGraph V E} (m : Matches A D) :
    exponent A = D.exponent := by
  simp only [exponent,DGraph.exponent,positive_iff A h m]

theorem pattern [Nonempty V] {B : Matrix V V ℝ} (h : Nonnegative A) (g : Nonnegative B)
    (eq : ∀ x y, A x y = 0 ↔ B x y = 0) :
    (Primitive A ↔ Primitive B) ∧ exponent A = exponent B := by
  have m : Matches B (associated A) := by
    intro i j
    rw [← associated_matches A,lt_iff_le_and_ne,lt_iff_le_and_ne]
    simp [h i j,g i j,ne_comm,eq i j]
  rw [primitive_iff A h (associated_matches A),primitive_iff B g m,
    exponent_eq A h (associated_matches A),exponent_eq B g m]
  exact ⟨Iff.rfl,rfl⟩

variable [Fintype E] (D : DGraph V E)

noncomputable def adjacency := D.adjMatrix.map (Nat.cast : ℕ → ℝ)

omit [Fintype V] in
theorem adjacency_matches : Matches (adjacency D) D := by
  intro i j
  rw [adjacency,map_apply,Nat.cast_pos,D.adj_pos]

omit [Fintype V] in
theorem adjacency_nonnegative : Nonnegative (adjacency D) := fun _ _ => Nat.cast_nonneg _

omit [Fintype V] in
theorem adjacency_binary (inj : Function.Injective D.ends) : Binary (adjacency D) := by
  intro x y
  rw [adjacency,map_apply]
  by_cases a : D.Arc x y
  · obtain ⟨e,he⟩ := a
    right
    have one : D.adjMatrix x y = 1 := by
      simp only [DGraph.adjMatrix,Matrix.of_apply,← card_filter]
      apply card_eq_one.mpr
      refine ⟨e,?_⟩
      ext i
      simp only [mem_filter,mem_univ,true_and,mem_singleton,← he,inj.eq_iff]
    rw [one,Nat.cast_one]
  left
  rw [Nat.cast_eq_zero]
  exact Nat.eq_zero_of_not_pos (mt (D.adj_pos _ _).mp a)

theorem recover_binary [Nonempty V] (h : Binary A) : adjacency (associated A) = A := by
  ext x y
  have m := (adjacency_matches (associated A) x y).trans (associated_matches A x y).symm
  rcases adjacency_binary _ (associated_injective A) x y with a|a <;>
    rcases h x y with b|b <;> simp_all

omit [Fintype V] in
theorem recover_graph [Nonempty V] (inj : Function.Injective D.ends) :
    D.Isomorphic (associated (adjacency D)) := by
  rw [DGraph.iso_iff inj (associated_injective _)]
  exact ⟨Equiv.refl _,fun x y => (adjacency_matches D x y).symm.trans (associated_matches _ _ _)⟩

end Xu.Matrices
