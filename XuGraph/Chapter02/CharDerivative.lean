import XuGraph.Chapter02.Cayley

namespace Xu
open Matrix Finset Polynomial
variable {V K : Type*} [Fintype V] [DecidableEq V] [CommRing K]

theorem derivative_determinant (A : Matrix V V K[X]) :
    derivative A.det = ∑ j, (A.updateCol j (fun i => derivative (A i j))).det := by
  simp only [det_apply',map_sum,derivative_mul,derivative_intCast,zero_mul,zero_add,
    derivative_prod_finset,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun σ _ => ?_
  congr 1
  rw [← prod_erase_mul _ (fun i => A.updateCol j (fun a => derivative (A a j)) (σ i) i)
    (mem_univ j),updateCol_self]
  congr 1
  exact prod_congr rfl fun i m => (updateCol_ne (mem_erase.mp m).1).symm

theorem derivative_charpoly (A : Matrix V V K) :
    derivative A.charpoly = ∑ i, A.charmatrix.adjugate i i := by
  rw [charpoly,derivative_determinant]
  refine sum_congr rfl fun i _ => ?_
  have d : (fun x => derivative (A.charmatrix x i)) = Pi.single i (1 : K[X]) := by
    ext x
    by_cases e : x = i
    · subst x;simp
    simp [charmatrix_apply_ne _ _ _ e,Pi.single_eq_of_ne e]
  rw [d,← cramer_apply,cramer_eq_adjugate_mulVec,mulVec_single_one]
  rfl

theorem derivative_principal (A : Matrix V V K) :
    derivative A.charpoly = ∑ i, (Cofactor.minor A i).charpoly := by
  rw [derivative_charpoly]
  refine sum_congr rfl fun i _ => ?_
  have h : Cofactor.minor A.charmatrix i = (Cofactor.minor A i).charmatrix := by
    ext x y
    simp [Cofactor.minor,charmatrix_apply,diagonal_apply,Subtype.val_inj]
  exact (Cofactor.principal A.charmatrix i).trans (congrArg Matrix.det h)

theorem derivative_charpoly_at_zero (A : Matrix V V K) :
    (derivative A.charpoly).eval 0 =
      (-1 : K)^(Fintype.card V - 1) * ∑ i, Cofactor.value A i i := by
  have z : (evalRingHom (0 : K)).mapMatrix A.charmatrix = (-1 : K) • A := by
    ext i j
    simp [charmatrix_apply,diagonal_apply,apply_ite]
  rw [derivative_charpoly,eval_finset_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  change (evalRingHom (0 : K)).mapMatrix A.charmatrix.adjugate i i = _
  rw [RingHom.map_adjugate,z,adjugate_smul]
  rfl

theorem derivative_zero_factor (e : V → K) (i : V) (z : e i = 0) :
    (derivative (∏ j, (X - C (e j)))).eval 0 =
      (-1 : K)^(Fintype.card V - 1) * ∏ j ∈ univ.erase i, e j := by
  rw [← mul_prod_erase _ _ (mem_univ i),z,map_zero,sub_zero,derivative_mul,derivative_X,
    one_mul,eval_add,eval_mul,eval_X,zero_mul,add_zero,eval_prod]
  simp only [eval_sub,eval_X,eval_C,zero_sub,prod_neg,card_erase_of_mem (mem_univ i),card_univ]

end Xu
