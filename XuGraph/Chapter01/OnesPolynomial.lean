import XuGraph.Chapter01.ShiftRoot
import XuGraph.Chapter01.DirectedMooreSpectrum
import XuGraph.Chapter01.MooreExamples

namespace Xu
open Matrix Polynomial Spectrum Finset

namespace Spectrum

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem annihilate_ones (A : Matrix V V ℂ) (r : ℂ)
    (left : A * J V = r • J V) (right : J V * A = r • J V)
    (nz : r ∉ (A+J V).charpoly.roots) :
    ∃ p : ℂ[X], aeval A p = J V := by
  let n : ℂ := Fintype.card V
  let P := n • (1 : Matrix V V ℂ) - J V
  let B := A+J V
  have jj : J V * J V = n • J V := by
    ext
    simp [Matrix.mul_apply,J,n]
  have ap : B * P = P * A := by
    unfold B P
    rw [add_mul,mul_sub,Matrix.mul_smul,Matrix.mul_one,left,mul_sub,
      Matrix.mul_smul,Matrix.mul_one,jj,sub_self,add_zero,sub_mul,Matrix.smul_mul,
      Matrix.one_mul,right]
  have comm (k : ℕ) : B^k * P = P * A^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ',pow_succ',Matrix.mul_assoc,ih,← Matrix.mul_assoc,ap,Matrix.mul_assoc]
  have jp (k : ℕ) : J V * A^k = r^k • J V := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ,← Matrix.mul_assoc,ih,Matrix.smul_mul,right,smul_smul,pow_succ]
  let q := B.charpoly
  have value : q.eval r ≠ 0 := fun e => nz ((mem_roots B.charpoly_monic.ne_zero).mpr e)
  have eq : P * aeval A q = 0 := by
    have z : aeval B q = 0 := Matrix.aeval_self_charpoly B
    rw [← Matrix.zero_mul P,← z,aeval_eq_sum_range,aeval_eq_sum_range,Matrix.mul_sum,Matrix.sum_mul]
    exact sum_congr rfl fun k _ => by rw [Matrix.smul_mul,comm k,Matrix.mul_smul]
  have eval : J V * aeval A q = q.eval r • J V := by
    rw [aeval_eq_sum_range,Matrix.mul_sum,eval_eq_sum_range,Finset.sum_smul]
    exact sum_congr rfl fun k _ => by rw [Matrix.mul_smul,jp k,smul_smul]
  unfold P at eq
  rw [sub_mul,Matrix.smul_mul,Matrix.one_mul,eval,sub_eq_zero] at eq
  refine ⟨(q.eval r)⁻¹ • n • q,?_⟩
  rw [map_smul,map_smul,eq,inv_smul_smul₀ value]

end Spectrum

namespace DGraph
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (D : DGraph V E)

theorem adj_J (x y : V) :
    (liftNat D.adjMatrix * J V) x y = D.outDegree x := by
  simp [J,Matrix.mul_apply,lift_entry,← Nat.cast_sum,D.adj_row]

theorem J_adj (x y : V) :
    (J V * liftNat D.adjMatrix) x y = D.inDegree y := by
  simp [J,Matrix.mul_apply,lift_entry,← Nat.cast_sum,D.adj_col]

theorem ones_iff :
    (∃ p : ℂ[X], aeval (liftNat D.adjMatrix) p = J V) ↔
      D.Strong ∧ ∃ d, D.Regular d := by
  constructor
  · rintro ⟨p,h⟩
    have comm : liftNat D.adjMatrix * J V = J V * liftNat D.adjMatrix := by
      rw [← h]
      have eq := congrArg (aeval (liftNat D.adjMatrix)) (mul_comm (X : ℂ[X]) p)
      simpa only [map_mul,aeval_X] using eq
    have degrees (x y) : D.outDegree x = D.inDegree y := by
      have e := congrArg (fun M => M x y) comm
      change (liftNat D.adjMatrix * J V) x y = (J V * liftNat D.adjMatrix) x y at e
      rw [D.adj_J,D.J_adj] at e
      exact_mod_cast e
    obtain ⟨a⟩ := D.vertices
    refine ⟨?_,D.inDegree a,fun x =>
      ⟨degrees x a,(degrees a x).symm.trans (degrees a a)⟩⟩
    intro x y
    by_contra nr
    have z (i : ℕ) : (D.adjMatrix^i) x y = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro pos
      obtain ⟨q,_⟩ := (D.pow_pos_iff i x y).mp pos
      exact nr q.reach
    have eq : (aeval (liftNat D.adjMatrix) p) x y = 1 := by rw [h];rfl
    rw [aeval_eq_sum_range,Matrix.sum_apply] at eq
    simp [lift_power,z] at eq
  rintro ⟨s,d,reg⟩
  apply annihilate_ones _ (d:ℂ) _ _ (D.shifted_nonroot s (fun x => (reg x).1))
  · ext x y
    rw [adj_J,(reg x).1]
    simp [J]
  ext x y
  rw [J_adj,(reg y).2]
  simp [J]

theorem cycle_polynomial (n : ℕ) :
    aeval (liftNat (cycleGraph n).adjMatrix) (∑ i ∈ range (n+1), (X : ℂ[X])^i) =
      J (Fin (n+1)) := by
  simp only [map_sum,map_pow,aeval_X]
  exact (cycleGraph n).moore_geometric (cycle_moore n)

end DGraph
end Xu
