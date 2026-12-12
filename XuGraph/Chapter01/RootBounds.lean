import XuGraph.Chapter01.CompleteSpectrum
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Algebra.Order.Chebyshev

namespace Xu
open Matrix Finset Spectrum
variable {V E : Type*} [Fintype V] [DecidableEq V]

theorem Spectrum.norm_row_bound {A : Matrix V V ℕ} {d : ℕ} {r : ℂ}
    (le : ∀ i, ∑ j, A i j ≤ d) (mem : r ∈ Spectrum.spectrum A) : ‖r‖ ≤ d := by
  obtain ⟨v,nz,eig⟩ := eigenpair (liftNat A) mem
  obtain ⟨a,na⟩ := Function.ne_iff.mp nz
  obtain ⟨x,_,mx⟩ := univ.exists_max_image (fun i => ‖v i‖) ⟨a,mem_univ a⟩
  have pos : 0 < ‖v x‖ := lt_of_lt_of_le (norm_pos_iff.mpr na) (mx a (mem_univ a))
  apply le_of_mul_le_mul_right _ pos
  calc
    ‖r‖ * ‖v x‖ = ‖(liftNat A *ᵥ v) x‖ := by rw [eig,Pi.smul_apply,smul_eq_mul,norm_mul]
    _ ≤ ∑ y, ‖liftNat A x y * v y‖ := norm_sum_le _ _
    _ ≤ ∑ y, (A x y:ℝ) * ‖v x‖ := by
      apply sum_le_sum
      intro i m
      rw [norm_mul,lift_entry,Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (mx i m) (Nat.cast_nonneg _)
    _ ≤ (d:ℝ) * ‖v x‖ := by
      rw [← sum_mul,← Nat.cast_sum]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le x)) pos.le

omit [DecidableEq V] in
theorem Spectrum.centered_bound (f : V → ℝ) (s : ∑ i, f i = 0) (x : V) :
    f x ^ 2 ≤ ((∑ i, f i ^ 2) * (Fintype.card V - 1:ℝ)) / Fintype.card V := by
  classical
  haveI : Nonempty V := ⟨x⟩
  have small := sq_sum_le_card_mul_sum_sq (s := univ.erase x) (f := f)
  rw [card_erase_of_mem (mem_univ x),card_univ,Nat.cast_sub Fintype.card_pos,Nat.cast_one] at small
  rw [← sum_erase_add _ _ (mem_univ x)] at s
  rw [eq_neg_of_add_eq_zero_left s,neg_sq] at small
  rw [← sum_erase_add _ _ (mem_univ x),le_div_iff₀ (by positivity : (0:ℝ) < Fintype.card V)]
  linarith

namespace UGraph
variable [Fintype E] (G : UGraph V E)

theorem adj_hermitian : (liftNat G.adjMatrix).IsHermitian := by
  apply IsHermitian.ext
  intro i j
  rw [lift_entry,lift_entry,star_natCast,G.adjMatrix_symm]

theorem trace_square (h : G.Simple) :
    ((liftNat G.adjMatrix)^2).trace = 2*(G.size:ℂ) := by
  rw [Matrix.trace,pow_two,← Nat.cast_ofNat (n := 2),← Nat.cast_mul,← G.handshaking,Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [diag_apply,Matrix.mul_apply,← G.adj_row i,Nat.cast_sum]
  apply sum_congr rfl
  intro j _
  rw [lift_entry,lift_entry,G.adjMatrix_symm j i]
  rcases G.simple_adj_value h i j with e | e <;> simp [e]

theorem spectral_moments (h : G.Simple) :
    ∃ f : V → ℝ, Spectrum.spectrum G.adjMatrix = univ.val.map (fun i => (f i:ℂ)) ∧
    ∑ i, f i = 0 ∧ ∑ i, f i ^ 2 = 2 * (G.size:ℝ) := by
  let f := G.adj_hermitian.eigenvalues
  have vals : Spectrum.spectrum G.adjMatrix = univ.val.map (fun i => (f i:ℂ)) :=
    G.adj_hermitian.roots_charpoly_eq_eigenvalues
  refine ⟨f,vals,Complex.ofReal_injective ?_,Complex.ofReal_injective ?_⟩
  · rw [Complex.ofReal_sum,Complex.ofReal_zero]
    change (univ.val.map (fun i => (f i:ℂ))).sum = 0
    rw [← vals,Spectrum.spectrum,characteristic,← trace_eq_sum_roots_charpoly,Matrix.trace]
    simp [lift_entry,G.simple_diag h]
  have tr := G.trace_square h
  rw [trace_power,show (liftNat G.adjMatrix).charpoly.roots = _ from vals,Multiset.map_map] at tr
  push_cast
  exact tr

theorem spectral_bound (h : G.Simple) {r : ℂ} (mem : r ∈ Spectrum.spectrum G.adjMatrix) :
    ‖r‖ ≤ Real.sqrt (2 * (G.size:ℝ) * ((G.order:ℝ)-1) / G.order) := by
  obtain ⟨f,e,z,sq⟩ := G.spectral_moments h
  rw [e] at mem
  obtain ⟨x,_,rfl⟩ := Multiset.mem_map.mp mem
  have le := centered_bound f z x
  rw [sq] at le
  apply Real.le_sqrt_of_sq_le
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact le

theorem regular_spectrum {d : ℕ} (reg : G.Regular d) :
    (d:ℂ) ∈ Spectrum.spectrum G.adjMatrix ∧ ∀ r ∈ Spectrum.spectrum G.adjMatrix, ‖r‖ ≤ d := by
  haveI := G.vertices
  have row (x) := (G.adj_row x).trans (reg x)
  exact ⟨regular_root row,fun _ m => norm_row_bound (fun x => (row x).le) m⟩

end UGraph
end Xu
