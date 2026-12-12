import XuGraph.Chapter03.PlaneLog

namespace Xu.PlaneLog
open Set Metric Bornology
open Complex (exp log)
noncomputable section

theorem change_of_log {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {f g : X → ℂ} (c : Continuous f) (d : Continuous g)
    (h : ∀ t, exp (f t) = exp (g t)) (x y : X) : f y - f x = g y - g x := by
  have e := log_unique (c.sub (continuous_const (y := f x))) (d.sub (continuous_const (y := g x)))
    (fun t => by simp only [Complex.exp_sub,h]) x (by simp)
  exact congrFun e y

theorem circle_obstruction {H : ℂ → ℂ} (c : Continuous H) (n : ∀ z, H z ≠ 0)
    (a : ℂ) (m : ℤ) (r : ℝ) (pos : 0 < r)
    (h : ∀ z, ‖z-a‖ = r → H z = (z-a)^m) : m = 0 := by
  let p : ℝ → ℂ := fun t => a + (r : ℂ) * exp (t * period)
  let b : ℝ → ℂ := fun t => m * (log r + t * period)
  have eq (t : ℝ) : p t - a = (r : ℂ) * exp (t * period) := add_sub_cancel_left _ _
  have l (t : ℝ) : ‖p t - a‖ = r := by
    rw [eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos,Complex.norm_exp]
    simp [period]
  obtain ⟨g,cg,lg⟩ := whole_log c n
  have v (t : ℝ) : exp (g (p t)) = exp (b t) := by
    dsimp [b]
    rw [lg,h _ (l t),eq,Complex.exp_int_mul,Complex.exp_add,
      Complex.exp_log (Complex.ofReal_ne_zero.mpr pos.ne')]
  have e := change_of_log (f := g ∘ p) (g := b) (cg.comp (by unfold p;fun_prop))
    (by unfold b;fun_prop) v 0 1
  have endpt : p 1 = p 0 := by simp [p,period,Complex.exp_two_pi_mul_I]
  have z : (m : ℂ) * period = 0 := by
    simp only [Function.comp_apply,endpt,sub_self,b,Complex.ofReal_zero,Complex.ofReal_one,
      zero_mul,one_mul,add_zero] at e
    rw [mul_add,add_sub_cancel_left] at e
    exact e.symm
  exact_mod_cast (mul_eq_zero.mp z).resolve_right period_ne

theorem local_obstruction {K : Set ℂ} (k : IsClosed K) (U : Region K)
    (b : IsBounded U.points) {a : ℂ} (p : a ∈ U.points) {f : ℂ → ℂ}
    (c : ContinuousOn f (closure U.points)) (n : ∀ z ∈ closure U.points, f z ≠ 0)
    (m : ℤ) (l : HasLog K (fun z => puncture a z ^ m * f z)) : m = 0 := by
  classical
  obtain ⟨g,cg,w⟩ := l
  obtain ⟨G,C,e⟩ := extend k cg
  let H := U.points.piecewise (fun z => exp (G z) / f z) (fun z => (z-a)^m)
  have away (z : ℂ) (t : z ∈ U.pointsᶜ) : z-a ≠ 0 :=
    sub_ne_zero.mpr (fun h => t (h.symm ▸ p))
  have cont : Continuous H := by
    apply continuous_piecewise
    · intro z hz
      have t := U.border k hz
      rw [e t,w z t,mul_div_cancel_right₀ _ (n z hz.1)]
      rfl
    · exact (Complex.continuous_exp.comp C).continuousOn.div c n
    rw [(U.isOpen k).isClosed_compl.closure_eq]
    exact (continuous_id.sub continuous_const).continuousOn.zpow₀ m fun z t => Or.inl (away z t)
  have non (z : ℂ) : H z ≠ 0 := by
    by_cases t : z ∈ U.points
    · rw [show H z = exp (G z) / f z from piecewise_eq_of_mem _ _ _ t]
      exact div_ne_zero (Complex.exp_ne_zero _) (n _ (subset_closure t))
    rw [show H z = (z-a)^m from piecewise_eq_of_notMem _ _ _ t]
    exact zpow_ne_zero _ (away _ t)
  obtain ⟨r,sub⟩ := b.subset_ball a
  have pos : 0 < r := by simpa using mem_ball.mp (sub p)
  apply circle_obstruction cont non a m r pos
  intro z eq
  have notin : z ∉ U.points := fun q => eq.not_lt (by simpa [dist_eq_norm] using mem_ball.mp (sub q))
  exact piecewise_eq_of_notMem _ _ _ notin

theorem product_obstruction {K : Set ℂ} (k : IsClosed K) {A : Type*} (U : A → Region K)
    (inj : Function.Injective U) (b : ∀ i, IsBounded (U i).points)
    (s : Finset A) (m : A → ℤ)
    (l : HasLog K (fun z => ∏ i ∈ s, puncture (U i).anchor z ^ m i)) :
    ∀ i ∈ s, m i = 0 := by
  classical
  intro i h
  have n : ∀ j ∈ s.erase i, ∀ z ∈ closure (U i).points, puncture (U j).anchor z ≠ 0 := by
    intro j hj z hz
    apply sub_ne_zero.mpr
    rintro rfl
    exact (Finset.mem_erase.mp hj).1 (inj ((U j).eq_of_mem (U i) (U j).anchor_mem
      ((U i).closure_out k hz (U j).anchor_out)))
  apply local_obstruction k (U i) (b i) (U i).anchor_mem
    (f := fun z => ∏ j ∈ s.erase i, puncture (U j).anchor z ^ m j)
  · apply continuousOn_finset_prod
    intro j hj
    exact (puncture_continuous _).continuousOn.zpow₀ _ fun z t => Or.inl (n j hj z t)
  · exact fun z t => Finset.prod_ne_zero_iff.mpr fun j hj => zpow_ne_zero _ (n j hj z t)
  exact l.congr fun z _ => (Finset.mul_prod_erase _ (fun j => puncture (U j).anchor z ^ m j) h).symm

end
end Xu.PlaneLog
