import XuGraph.Chapter01.Extrema
import XuGraph.Chapter01.Isomorphisms
import Mathlib.Algebra.Group.Fin.Basic

namespace Xu
open Finset

def oneArc (n : ℕ) (hn : 2 ≤ n) : DGraph (Fin n) Unit :=
  ⟨⟨⟨0, by omega⟩⟩, fun _ => (⟨0, by omega⟩, ⟨1, by omega⟩)⟩

theorem unequal_degrees (n : ℕ) (hn : 2 ≤ n) :
    let D := oneArc n hn
    D.Simple ∧ ∃ x y, x ≠ y ∧ D.outDegree x ≠ D.outDegree y ∧ D.inDegree x ≠ D.inDegree y := by
  have ne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
  refine ⟨⟨fun _ => ne, fun _ _ _ => Subsingleton.elim _ _⟩, _, _, ne, ?_, ?_⟩ <;>
    simp [DGraph.outDegree, DGraph.inDegree, DGraph.tail, DGraph.head, oneArc]

theorem odd_degrees_directed :
    let D := singleArc false true
    D.Simple ∧ Odd #{x | Odd (D.outDegree x)} ∧ Odd #{x | Odd (D.inDegree x)} := by
  intro D
  have o : (univ.filter (fun x => Odd (D.outDegree x))) = {false} := by
    ext x
    cases x <;> simp [DGraph.outDegree, DGraph.tail, D, singleArc]
  have i : (univ.filter (fun x => Odd (D.inDegree x))) = {true} := by
    ext x
    cases x <;> simp [DGraph.inDegree, DGraph.head, D, singleArc]
  rw [o, i]
  exact ⟨⟨fun _ => Bool.false_ne_true, fun _ _ _ => Subsingleton.elim _ _⟩, odd_one, odd_one⟩

variable {n k : ℕ} [NeZero n]

def stepSize (hk : k < n) (j : Fin k) : Fin n := ⟨j.val + 1, by omega⟩

def circulant (hk : k < n) : DGraph (Fin n) (Fin n × Fin k) :=
  ⟨inferInstance, fun e => (e.1, e.1 + stepSize hk e.2)⟩

theorem circulant_simple (hk : k < n) : (circulant hk).Simple := by
  constructor
  · rintro ⟨x,j⟩ h
    have e : x + 0 = x + stepSize hk j := by rw [add_zero]; exact h
    have z := congrArg Fin.val (add_left_cancel e)
    simp [stepSize] at z
  · rintro ⟨x,i⟩ ⟨y,j⟩ h
    change (x, x + stepSize hk i) = (y, y + stepSize hk j) at h
    obtain ⟨rfl, e⟩ := Prod.mk.inj h
    have eq := congrArg Fin.val (add_left_cancel e)
    simp only [stepSize, Nat.succ_inj] at eq
    exact Prod.ext rfl (Fin.ext eq)

theorem circulant_regular (hk : k < n) : (circulant hk).Regular k := by
  intro x
  constructor
  · unfold DGraph.outDegree
    rw [Fintype.sum_prod_type, sum_comm]
    have one (i : Fin k) : (∑ y, if (circulant hk).tail (y,i) = x then 1 else 0) = 1 := by
      change (∑ y, if y = x then 1 else 0) = 1
      rw [sum_ite_eq', if_pos (mem_univ _)]
    simp [one]
  · unfold DGraph.inDegree
    rw [Fintype.sum_prod_type, sum_comm]
    have one (i : Fin k) : (∑ y, if (circulant hk).head (y,i) = x then 1 else 0) = 1 := by
      simp [DGraph.head, circulant, ← eq_sub_iff_add_eq]
    simp [one]

end Xu
