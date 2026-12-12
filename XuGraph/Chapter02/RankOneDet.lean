import XuGraph.Chapter02.MatrixTree

namespace Xu
open Matrix Finset
variable {V K : Type*} [Fintype V] [DecidableEq V] [CommRing K]

theorem row_vector_det (A : Matrix V V K) (v : V → K) (i : V) :
    (A.updateRow i v).det = ∑ j, A.adjugate j i * v j := by
  rw [← cramer_transpose_apply,cramer_eq_adjugate_mulVec,← adjugate_transpose]
  rfl

theorem rank_one_det (A : Matrix V V K) (u v : V → K) :
    (A + vecMulVec u v).det = A.det + ∑ i, u i * (∑ j, A.adjugate j i * v j) := by
  let B (S : Finset V) : Matrix V V K := Matrix.of fun i j =>
    A i j + if i ∈ S then u i * v j else 0
  have form (S : Finset V) : (B S).det = A.det + ∑ i ∈ S, u i * (A.updateRow i v).det := by
    induction S using Finset.induction_on with
    | empty =>
      have e : B ∅ = A := by ext;simp [B]
      simp [e]
    | @insert i S n ih =>
      have add : B (insert i S) = (B S).updateRow i (B S i + u i • v) := by
        ext x y
        by_cases eq : x = i
        · subst x
          simp [B,n]
        rw [updateRow_ne eq]
        simp [B,eq]
      have same : ((B S).updateRow i v).det = (A.updateRow i v).det := by
        refine det_eq_of_forall_row_eq_smul_add_const
          (fun x => if x ∈ S then u x else 0) i (if_neg n) ?_
        intro x y
        by_cases eq : x = i
        · subst x
          simp [n]
        rw [updateRow_ne eq,updateRow_ne eq,updateRow_self]
        simp [B,ite_mul]
      rw [add,det_updateRow_add,updateRow_eq_self,det_updateRow_smul,same,ih,sum_insert n]
      ac_rfl
  have e : B univ = A + vecMulVec u v := by ext;simp [B,vecMulVec_apply]
  simp only [← e,form,row_vector_det]

theorem scalar_rank_one (c : K) (u v : V → K) :
    (c • (1 : Matrix V V K) + vecMulVec u v).det =
      c ^ Fintype.card V + c ^ (Fintype.card V - 1) * ∑ i, u i * v i := by
  rw [rank_one_det,det_smul,det_one,mul_one,adjugate_smul,adjugate_one,mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simp [Matrix.one_apply,mul_left_comm]

def allOnes (V : Type*) (K : Type*) [One K] : Matrix V V K := Matrix.of fun _ _ => 1

theorem det_shift_ones (c : K) :
    (c • (1 : Matrix V V K) + allOnes V K).det =
      c ^ Fintype.card V + c ^ (Fintype.card V - 1) * (Fintype.card V : K) := by
  have h : allOnes V K = vecMulVec (fun _ => (1 : K)) (fun _ => (1 : K)) := by
    ext;simp [allOnes,vecMulVec_apply]
  rw [h,scalar_rank_one]
  simp

end Xu
