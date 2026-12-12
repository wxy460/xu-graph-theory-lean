import XuGraph.Chapter01.GraphSpectrum
import XuGraph.Chapter01.LineCounts

namespace Xu
open Matrix Polynomial Finset Spectrum
variable {V E : Type*} [Fintype V] [DecidableEq V]

namespace Spectrum

noncomputable def polynomials (A : Matrix V V ℂ) : Submodule ℂ (Matrix V V ℂ) :=
  (aeval (R := ℂ) A).range.toSubmodule

theorem mem_polynomials (A M : Matrix V V ℂ) :
    M ∈ polynomials A ↔ ∃ p : ℂ[X], aeval A p = M := Iff.rfl

theorem dependent (A : Matrix V V ℂ) :
    ¬LinearIndependent ℂ (fun i : Fin (Fintype.card V+1) => A^i.val) := by
  intro h
  have e := A.aeval_self_charpoly
  rw [aeval_eq_sum_range,A.charpoly_natDegree_eq_dim,Finset.sum_range] at e
  have zero := Fintype.linearIndependent_iff.mp h (fun i => A.charpoly.coeff i.val)
    e (Fin.last _)
  rw [Fin.val_last,← A.charpoly_natDegree_eq_dim,A.charpoly_monic.coeff_natDegree] at zero
  exact one_ne_zero zero

end Spectrum

namespace DGraph
variable (D : DGraph V E)

omit [DecidableEq V] in
theorem realizes_each_distance {d i : ℕ} (diam : D.diameter = d) (le : i ≤ d) :
    ∃ x y, D.distance x y = i := by
  obtain ⟨x,y,h⟩ := Chain.diametral D.step D.vertices
  replace h : D.distance x y = d := h.trans diam
  clear diam
  induction d,le using Nat.le_induction generalizing x with
  | base => exact ⟨x,y,h⟩
  | succ d hle ih =>
    obtain ⟨z,_,e⟩ := Chain.next_shorter h
    exact ih _ e

variable [Fintype E]

theorem first_positive_power {i : ℕ} {x y : V} (eq : D.distance x y = i) :
    (liftNat D.adjMatrix ^ i) x y ≠ 0 ∧
    ∀ j : ℕ, j < i → (liftNat D.adjMatrix ^ j) x y = 0 := by
  obtain ⟨p,len⟩ := Chain.realized (R := D.step) (x := x) (y := y)
    (Chain.distance_finite.mp (by rw [show Chain.distance D.step x y = i from eq];simp))
  constructor
  · rw [lift_power,Nat.cast_ne_zero]
    exact ((D.pow_pos_iff i x y).mpr ⟨p,Nat.cast_injective (len.trans eq)⟩).ne'
  intro j hj
  rw [lift_power,Nat.cast_eq_zero]
  apply Nat.eq_zero_of_not_pos
  intro m
  obtain ⟨q,l⟩ := (D.pow_pos_iff j x y).mp m
  exact hj.not_ge (ENat.coe_le_coe.mp (eq.symm.le.trans (q.distance_le.trans_eq (congrArg Nat.cast l))))

theorem independent_powers {d : ℕ} (diam : D.diameter = d) :
    LinearIndependent ℂ (fun i : Fin (d+1) => liftNat D.adjMatrix ^ i.val) := by
  apply Fintype.linearIndependent_iff.mpr
  intro f zero k
  by_contra ne
  let S := univ.filter (fun i => f i ≠ 0)
  have m : S.Nonempty := ⟨k,mem_filter.mpr ⟨mem_univ _,ne⟩⟩
  let i := S.max' m
  have mi : f i ≠ 0 := (mem_filter.mp (S.max'_mem m)).2
  obtain ⟨x,y,dist⟩ := D.realizes_each_distance diam (Nat.le_of_lt_succ i.isLt)
  obtain ⟨nz,early⟩ := D.first_positive_power dist
  have entry := congrArg (fun A : Matrix V V ℂ => A x y) zero
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply] at entry
  rw [sum_eq_single_of_mem i (mem_univ i)] at entry
  · exact mul_ne_zero mi nz entry
  intro j _ diff
  by_cases n : f j = 0
  · rw [n,zero_mul]
  have small : j < i := lt_of_le_of_ne (le_max' S j (mem_filter.mpr ⟨mem_univ _,n⟩)) diff
  rw [early _ small,mul_zero]

theorem dependent_powers :
    ¬LinearIndependent ℂ (fun i : Fin (D.order+1) => liftNat D.adjMatrix ^ i.val) :=
  Spectrum.dependent _

theorem infinite_diameter_example :
    (singleArc false true).diameter = ⊤ ∧
    ¬LinearIndependent ℂ (fun i : Fin 3 => liftNat (singleArc false true).adjMatrix ^ i.val) := by
  refine ⟨?_,(singleArc false true).dependent_powers⟩
  by_contra h
  exact single_arc_exception.2.2 ((singleArc false true).diameter_finite.mp h)

end DGraph
end Xu
