import XuGraph.Chapter06.FaceFlow

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {D H : DGraph V E} {k m : ℕ}
  {x y z : V} {e a : E} {f g : E → ℤ}

namespace DGraph

variable {K : DGraph W E} {s : E → ℝ}
  [Fintype V] [Fintype W] [Fintype E] [DecidableEq V] [DecidableEq W] [DecidableEq E]

omit [Fintype W] [Fintype V] [DecidableEq W] in
theorem tension_path (p : V → ℤ) (q : D.underlying.Walk x y) :
    (∑ i, D.arrowSum q i * D.tension p i) = p x - p y := by
  apply Int.cast_injective (α := ℝ)
  simpa only [Int.cast_sum,Int.cast_mul,arrow_real,tension,Int.cast_sub,mul_comm,dotProduct,
    potentialDiff] using D.path_evaluation q (fun v => (p v : ℝ))

namespace Coherent

theorem integral_path (h : D.Coherent K s) (b : K.IntegerFlow f) :
    ∃ p : V → ℤ, ∀ x y (q : D.underlying.Walk x y),
      (∑ i, D.arrowSum q i * (signValue s i * f i)) = p x - p y := by
  obtain ⟨p,u⟩ := h.potential b
  exact ⟨p,fun _ _ q => by simp_rw [← u]; exact tension_path p q⟩

theorem period (h : D.Coherent K s) (b : K.IntegerFlow f) (q : D.underlying.Walk x x) :
    (∑ i, D.arrowSum q i * (signValue s i * f i)) = 0 := by
  obtain ⟨p,a⟩ := h.integral_path b
  rw [a,sub_self]

theorem path_independent (h : D.Coherent K s) (b : K.IntegerFlow f)
    (q r : D.underlying.Walk x y) :
    (∑ i, D.arrowSum q i * (signValue s i * f i)) =
      ∑ i, D.arrowSum r i * (signValue s i * f i) := by
  obtain ⟨p,u⟩ := h.integral_path b
  rw [u,u]

theorem path_color (h : D.Coherent K s) (b : K.NZFlow k f) (a : 0 < k) (x : V) :
    ∃ c : V → Fin k, D.underlying.Proper k c ∧ (c x).val = 0 ∧
      ∀ u v (q : D.underlying.Walk u v),
        (c u).val - ((c v).val : ℤ) ≡
          (∑ i, D.arrowSum q i * (signValue s i * f i)) [ZMOD (k : ℤ)] := by
  obtain ⟨p,u⟩ := h.potential b.1.1
  obtain ⟨c,z,t⟩ := residue_colors (D := D) a p x
  refine ⟨c,proper_of_tension ?_ ?_ t,z,fun v w q => ?_⟩
  · intro i
    rw [u,← abs_ne_zero,sign_size,abs_ne_zero]
    exact b.2 i
  · intro i
    rw [u,sign_size]
    exact b.1.2 i
  simp_rw [← u]
  have j := tension_path (D := D) (fun i => (c i).val) q
  rw [← j]
  apply Int.modEq_iff_dvd.mpr
  rw [← sum_sub_distrib]
  apply dvd_sum
  intro i _
  rw [← mul_sub]
  exact dvd_mul_of_dvd_right (Int.modEq_iff_dvd.mp (t i)) _

end Coherent

omit [Fintype W] [DecidableEq E] in
theorem Coherent.balance (h : D.Coherent K s) {c : V → Fin k} (r : D.underlying.Proper k c)
    (x : W) :
    ∑ i, K.incidence x i * D.fromColors s c i = 0 :=
  integer_iff.mp (h.flow r).1.1 x

end DGraph

end
end Xu
