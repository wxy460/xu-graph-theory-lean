import XuGraph.Chapter01.PerronLimit
import XuGraph.Chapter01.RootBounds

namespace Xu
open Matrix Finset Spectrum

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Perron
variable (A : Matrix V V ℝ)

theorem norm_feasible (nn : ∀ i j, 0 ≤ A i j) {z : ℂ}
    (m : z ∈ (A.map Complex.ofReal).charpoly.roots) :
    ∃ q ∈ feasible A, q.1 = ‖z‖ := by
  obtain ⟨v,nv,eig⟩ := eigenpair (A.map Complex.ofReal) m
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nv
  refine ⟨_,normalized A (x := fun j => ‖v j‖) (norm_nonneg _) (fun _ => norm_nonneg _)
    (sum_pos' (fun _ _ => norm_nonneg _) ⟨i,mem_univ _,norm_pos_iff.mpr hi⟩) ?_,rfl⟩
  intro x
  calc
    ‖z‖ * ‖v x‖ = ‖(A.map Complex.ofReal *ᵥ v) x‖ := by
      rw [eig,Pi.smul_apply,smul_eq_mul,norm_mul]
    _ ≤ ∑ y, ‖(A x y:ℂ)*v y‖ := norm_sum_le _ _
    _ = _ := by
      refine sum_congr rfl fun y _ => ?_
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (nn x y)]

theorem root_of_vector {r : ℝ} {x : V → ℝ} (mem : x ∈ stdSimplex ℝ V)
    (eig : A *ᵥ x = r • x) : (r:ℂ) ∈ (A.map Complex.ofReal).charpoly.roots := by
  apply eigen_root _ (v := fun i => (x i:ℂ))
  · intro e
    obtain ⟨i,_,nz⟩ := exists_ne_zero_of_sum_ne_zero (mem.2.trans_ne one_ne_zero)
    exact nz (Complex.ofReal_eq_zero.mp (congrFun e i))
  funext i
  have e := congrArg Complex.ofReal (congrFun eig i)
  simpa only [mulVec,dotProduct,Pi.smul_apply,smul_eq_mul,map_apply,Complex.ofReal_sum,
    Complex.ofReal_mul] using e

theorem perron_frobenius [Nonempty V] (nn : ∀ i j, 0 ≤ A i j) :
    ∃ (r : ℝ) (x : V → ℝ), 0 ≤ r ∧ x ∈ stdSimplex ℝ V ∧ A *ᵥ x = r • x ∧
      (r:ℂ) ∈ (A.map Complex.ofReal).charpoly.roots ∧
      (∀ z ∈ (A.map Complex.ofReal).charpoly.roots, ‖z‖ ≤ r) ∧
      ∀ q ∈ feasible A, q.1 ≤ r := by
  obtain ⟨r,x,nr,mem,eig,top⟩ := nonnegative_eigenpair A nn
  refine ⟨r,x,nr,mem,eig,root_of_vector A mem eig,?_,top⟩
  intro z h
  obtain ⟨q,m,e⟩ := norm_feasible A nn h
  exact e ▸ top q m

end Perron

namespace Spectrum
variable (A : Matrix V V ℕ)

theorem largest_exists [Nonempty V] :
    ∃ (r : ℝ) (x : V → ℝ), IsLargest A r ∧ x ∈ stdSimplex ℝ V ∧
      (∀ i, (∑ j, (A i j:ℝ)*x j) = r*x i) ∧
      ∀ q ∈ Perron.feasible (A.map Nat.cast), q.1 ≤ r := by
  have cast : (A.map (Nat.cast : ℕ → ℝ)).map Complex.ofReal = liftNat A := by
    ext
    rw [map_apply,map_apply,lift_entry,Complex.ofReal_natCast]
  obtain ⟨r,x,nr,mem,eig,m,all,top⟩ := Perron.perron_frobenius (A.map Nat.cast)
    (fun _ _ => Nat.cast_nonneg _)
  rw [cast] at m all
  exact ⟨r,x,⟨nr,m,all⟩,mem,fun i => congrFun eig i,top⟩

theorem largest_unique {r t : ℝ} (h : IsLargest A r) (g : IsLargest A t) : r = t := by
  have le := g.2.2 _ h.2.1
  have ge := h.2.2 _ g.2.1
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h.1] at le
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg g.1] at ge
  exact le_antisymm le ge

end Spectrum
end Xu
