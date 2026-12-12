import XuGraph.Chapter01.GraphLaplacian
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Logic.Equiv.Option

namespace Xu
open Matrix Finset

namespace Cofactor
variable {V K : Type*} [Fintype V] [DecidableEq V] [CommRing K] [IsDomain K]

def value (A : Matrix V V K) (i j : V) := A.adjugate j i

theorem row_constant (A : Matrix V V K) (h : ∀ i, ∑ j, A i j = 0) (i j k : V) :
    value A i j = value A i k := by
  let b := (Pi.single j (1:K) - Pi.single k 1 : V → K)
  have van : (A.updateRow i b).det = 0 := by
    by_contra ne
    have sum : A.updateRow i b *ᵥ (fun _ => (1:K)) = 0 := by
      funext v
      simp only [mulVec,dotProduct,mul_one,Pi.zero_apply]
      by_cases m : v = i
      · subst v
        simp [b,Pi.single_apply,sum_sub_distrib]
      simp only [updateRow_ne m,h]
    have z := congrFun (eq_zero_of_mulVec_eq_zero ne sum) i
    exact one_ne_zero z
  have eq := det_updateRow_add A i b (Pi.single k 1)
  rw [van,zero_add,show b + Pi.single k 1 = Pi.single j 1 from sub_add_cancel _ _] at eq
  rwa [value,value,adjugate_apply,adjugate_apply]

theorem constant (A : Matrix V V K) (row : ∀ i, ∑ j, A i j = 0)
    (col : ∀ j, ∑ i, A i j = 0) (i j k l : V) : value A i j = value A k l := by
  refine (row_constant A row i j l).trans ?_
  have eq := row_constant Aᵀ col l i k
  simpa only [value,← adjugate_transpose,transpose_apply] using eq

abbrev Rest (i : V) := {v : V // v ≠ i}

def minor (A : Matrix V V K) (i : V) : Matrix (Rest i) (Rest i) K :=
  A.submatrix Subtype.val Subtype.val

omit [IsDomain K] in
theorem principal (A : Matrix V V K) (i : V) : value A i i = (minor A i).det := by
  let e : (Rest i ⊕ Unit) ≃ V :=
    (Equiv.optionEquivSumPUnit _).symm.trans (Equiv.optionSubtypeNe i)
  let B := Matrix.of (fun j : Rest i => fun _ : Unit => A j.val i)
  have eq : (A.updateRow i (Pi.single i 1)).submatrix e e =
      fromBlocks (minor A i) B 0 (1 : Matrix Unit Unit K) := by
    ext a b
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        change A.updateRow i (Pi.single i 1) a.val b.val = A a.val b.val
        rw [updateRow_ne a.property]
      | inr b =>
        change A.updateRow i (Pi.single i 1) a.val i = A a.val i
        rw [updateRow_ne a.property]
    | inr a =>
      cases b with
      | inl b =>
        change A.updateRow i (Pi.single i 1) i b.val = 0
        rw [updateRow_self,Pi.single_apply,if_neg b.property]
      | inr b =>
        change A.updateRow i (Pi.single i 1) i i = (1 : Matrix Unit Unit K) a b
        simp
  rw [value,adjugate_apply,← det_submatrix_equiv_self e,eq,det_fromBlocks_zero₂₁,
    det_one,mul_one]

end Cofactor

variable {V E : Type*} [DecidableEq V] [Fintype E]

def DGraph.deleteRow (D : DGraph V E) (v : V) : Matrix (Cofactor.Rest v) E ℤ :=
  D.incidence.submatrix Subtype.val id

variable [Fintype V]

theorem UGraph.laplace_cofactors (G : UGraph V E) (i j k l : V) :
    Cofactor.value G.laplace i j = Cofactor.value G.laplace k l := by
  apply Cofactor.constant _ G.laplace_sum
  intro b
  have h (a : V) : G.laplace a b = G.laplace b a :=
    congrArg (fun M : Matrix V V ℤ => M b a) G.laplace_transpose
  simp_rw [h]
  exact G.laplace_sum _

theorem DGraph.incidence_cofactor (D : DGraph V E) (i j v : V) :
    Cofactor.value (D.incidence * D.incidenceᵀ) i j =
      (D.deleteRow v * (D.deleteRow v)ᵀ).det := by
  rw [← D.laplace_eq,D.underlying.laplace_cofactors i j v v,Cofactor.principal,D.laplace_eq,
    Cofactor.minor,submatrix_mul D.incidence D.incidenceᵀ _ id _ Function.bijective_id]
  rfl

end Xu
