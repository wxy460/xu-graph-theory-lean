import XuGraph.Chapter01.AdjacencyPolynomials
import XuGraph.Chapter01.Converse

namespace Xu
open Matrix Finset Spectrum
variable {V E : Type*} [DecidableEq V] [Fintype E] (D : DGraph V E)

namespace DGraph

theorem reverse_adj : D.reverse.adjMatrix = D.adjMatrixᵀ := by
  ext x y
  rw [adj_entry,transpose_apply,adj_entry]
  apply sum_congr rfl
  intro i _
  change (if D.head i = x ∧ D.tail i = y then _ else _) = _
  simp only [and_comm]

variable [Fintype V]

theorem reverse_spectrum : Spectrum.spectrum D.reverse.adjMatrix = Spectrum.spectrum D.adjMatrix := by
  have eq : liftNat D.reverse.adjMatrix = (liftNat D.adjMatrix)ᵀ := by
    rw [reverse_adj]
    rfl
  rw [Spectrum.spectrum,Spectrum.spectrum,characteristic,characteristic,eq,charpoly_transpose]

omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem strong_reverse (s : D.Strong) : D.reverse.Strong := by
  intro x y
  rw [← D.reverse.distance_finite,reverse_distance,D.distance_finite]
  exact s y x

theorem constant_harmonic {f : V → ℝ} (s : D.Strong)
    (harmonic : ∀ x, ∑ y, (D.adjMatrix x y : ℝ)*f y = (D.outDegree x : ℝ)*f x) :
    ∀ x y, f x = f y := by
  haveI := D.vertices
  obtain ⟨a,_,mx⟩ := univ.exists_max_image f univ_nonempty
  have equal (x) : f a = f x := by
    have r := s a x
    induction r with
    | refl => rfl
    | @tail x y _ arc ih =>
      have le (z) (_ : z ∈ (univ : Finset V)) :
          (D.adjMatrix x z : ℝ)*f z ≤ D.adjMatrix x z*f a :=
        mul_le_mul_of_nonneg_left (mx z (mem_univ _)) (Nat.cast_nonneg _)
      have eq := (sum_eq_sum_iff_of_le le).mp (by
        rw [harmonic x,← sum_mul,← Nat.cast_sum,D.adj_row,ih]) y (mem_univ _)
      exact (mul_left_cancel₀ (Nat.cast_ne_zero.mpr ((D.adj_pos x y).mpr arc).ne') eq).symm
  exact fun x y => (equal x).symm.trans (equal y)

theorem shifted_real_zero {d : ℕ} (s : D.Strong) (reg : ∀ x, D.outDegree x = d)
    (f : V → ℝ)
    (eq : ∀ x, (∑ y, (D.adjMatrix x y : ℝ)*f y) + ∑ y, f y = (d : ℝ)*f x) :
    ∀ x, f x = 0 := by
  haveI := D.vertices
  obtain ⟨a,_,mx⟩ := univ.exists_max_image f univ_nonempty
  obtain ⟨b,_,mn⟩ := univ.exists_min_image f univ_nonempty
  have low : ∑ y, (D.adjMatrix a y:ℝ)*f y ≤ (d:ℝ)*f a := by
    rw [← reg a,← D.adj_row, Nat.cast_sum,sum_mul]
    exact sum_le_sum fun i m => mul_le_mul_of_nonneg_left (mx i m) (Nat.cast_nonneg _)
  have high : (d:ℝ)*f b ≤ ∑ y, (D.adjMatrix b y:ℝ)*f y := by
    rw [← reg b,← D.adj_row,Nat.cast_sum,sum_mul]
    exact sum_le_sum fun i m => mul_le_mul_of_nonneg_left (mn i m) (Nat.cast_nonneg _)
  have zero : ∑ y, f y = 0 := by linarith [eq a,eq b]
  have all := D.constant_harmonic (f := f) s (fun x => by simpa [zero,reg] using eq x)
  intro x
  have val : ∑ y, f y = ∑ _y : V, f x := sum_congr rfl fun y _ => all y x
  rw [val,sum_const,card_univ,nsmul_eq_mul] at zero
  exact (mul_eq_zero.mp zero).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')

theorem shifted_nonroot {d : ℕ} (s : D.Strong) (reg : ∀ x, D.outDegree x = d) :
    (d : ℂ) ∉ (liftNat D.adjMatrix + J V).charpoly.roots := by
  intro mem
  obtain ⟨v,nz,eig⟩ := eigenpair _ mem
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
  change v i ≠ 0 at hi
  let w := (v i)⁻¹ • v
  have eq : (liftNat D.adjMatrix + J V) *ᵥ w = (d : ℂ) • w := by
    unfold w
    rw [mulVec_smul,eig,smul_comm]
  rw [add_mulVec,vector_J] at eq
  have e (x) := congrArg Complex.re (congrFun eq x)
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mulVec,dotProduct,lift_entry,
    Complex.add_re,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,
    sub_zero,Complex.re_sum] at e
  have zero := D.shifted_real_zero s reg (fun x => (w x).re) e i
  simp [w,hi] at zero

end DGraph
end Xu
