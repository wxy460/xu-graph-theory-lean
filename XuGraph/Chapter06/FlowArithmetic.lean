import XuGraph.Chapter06.TutteLift

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {D H : DGraph V E} {k m : ℕ}
  {x y z : V} {e a : E} {f g : E → ℤ}

namespace DGraph
variable [Fintype E]

theorem IntegerFlow.add (a : D.IntegerFlow f) (b : D.IntegerFlow g) :
    D.IntegerFlow fun i => f i + g i := by
  classical
  rw [integer_iff]
  intro v
  simpa only [netFlux,mul_add,sum_add_distrib] using
    congrArg₂ (· + ·) (integer_iff.mp a v) (integer_iff.mp b v)

theorem IntegerFlow.sub (a : D.IntegerFlow f) (b : D.IntegerFlow g) :
    D.IntegerFlow fun i => f i - g i := by
  classical
  rw [integer_iff]
  intro v
  simpa only [netFlux,mul_sub,sum_sub_distrib] using
    congrArg₂ (· - ·) (integer_iff.mp a v) (integer_iff.mp b v)

theorem IntegerFlow.scale (a : D.IntegerFlow f) (t : ℤ) :
    D.IntegerFlow fun i => t * f i := by
  classical
  rw [integer_iff]
  intro v
  simpa only [netFlux,mul_left_comm _ t,← mul_sum,mul_zero] using
    congrArg (t * ·) (integer_iff.mp a v)

theorem IntegerFlow.unscale {t : ℤ} (a : D.IntegerFlow f) (p : t ≠ 0)
    (h : ∀ i, t * g i = f i) : D.IntegerFlow g := by
  classical
  rw [integer_iff]
  intro v
  apply mul_left_cancel₀ p
  rw [mul_zero,← integer_iff.mp a v]
  simp only [netFlux,mul_sum,mul_left_comm t,h]

theorem IntegerFlow.quotient {t : ℤ} (a : D.IntegerFlow f) (p : t ≠ 0)
    (h : ∀ i, t ∣ f i) : ∃ g, D.IntegerFlow g ∧ ∀ i, t * g i = f i := by
  choose g w using h
  exact ⟨g,a.unscale p (fun i => (w i).symm),fun i => (w i).symm⟩

theorem KFlow.combine (a : D.KFlow k f) (b : D.KFlow m g) (u : 0 < k) :
    D.KFlow (k*m) fun i => f i + (k : ℤ) * g i := by
  refine ⟨a.1.add (b.1.scale _),fun i => ?_⟩
  have e : |f i| < (k : ℤ) := a.2 i
  have r : |g i| + 1 ≤ (m : ℤ) := by have := b.2 i; omega
  have q := mul_le_mul_of_nonneg_left r (show (0 : ℤ) ≤ k by omega)
  rw [mul_add,mul_one] at q
  rw [Nat.cast_mul]
  apply lt_of_le_of_lt (abs_add_le _ _)
  rw [abs_mul,abs_of_pos (show (0 : ℤ) < k by exact_mod_cast u)]
  omega

theorem KFlow.combine_nz (a : D.KFlow k f) (b : D.KFlow m g) (u : 0 < k)
    (c : ∀ i, f i ≠ 0 ∨ g i ≠ 0) :
    D.NZFlow (k*m) (fun i => f i + (k : ℤ) * g i) := by
  refine ⟨a.combine b u,fun i z => ?_⟩
  change f i + (k : ℤ) * g i = 0 at z
  have n : f i = 0 := by
    by_contra t
    exact nz_residue t (a.2 i) (Int.modEq_zero_iff_dvd.mpr ⟨-g i,by rw [mul_neg];omega⟩)
  rw [n,zero_add] at z
  exact (c i).resolve_left (not_not.mpr n) ((mul_eq_zero.mp z).resolve_left (by omega))

theorem combine_both (a : D.KFlow k f) (b : D.KFlow m g) (u : 0 < k) (v : 0 < m)
    (c : ∀ i, f i ≠ 0 ∨ g i ≠ 0) :
    D.NZFlow (k*m) (fun i => (m : ℤ) * f i + g i) ∧
    D.NZFlow (k*m) (fun i => f i + (k : ℤ) * g i) := by
  refine ⟨?_,a.combine_nz b u c⟩
  rw [Nat.mul_comm k m,show (fun i => (m : ℤ) * f i + g i) = fun i => g i + m * f i by
    funext i;rw [add_comm]]
  exact b.combine_nz a v (fun i => (c i).symm)

theorem IntegerFlow.reduce (a : D.IntegerFlow f) [Fintype V] (u : 0 < k) :
    ∃ f₁ f₂, D.KFlow k f₁ ∧ D.IntegerFlow f₂ ∧ ∀ i, f i = f₁ i + (k : ℤ) * f₂ i := by
  classical
  obtain ⟨f₁,b,r⟩ := (a.modFlow k).lift u
  obtain ⟨f₂,t,y⟩ := (a.sub b.1).quotient (t := (k : ℤ)) (by omega)
    (fun i => Int.modEq_iff_dvd.mp (r i).symm)
  exact ⟨f₁,f₂,b,t,fun i => by rw [y];omega⟩

theorem NZFlow.factors [Fintype V] (a : D.NZFlow (k*m) f) (u : 0 < k) (v : 0 < m) :
    ∃ f₁ f₂, D.KFlow k f₁ ∧ D.KFlow m f₂ ∧ ∀ i, f₁ i ≠ 0 ∨ f₂ i ≠ 0 := by
  classical
  obtain ⟨p,q,b,t,e⟩ := a.1.1.reduce u
  obtain ⟨r,s,w⟩ := (t.modFlow m).lift v
  refine ⟨p,r,b,s,fun i => or_iff_not_imp_left.mpr fun m₁ m₂ => a.modular.2 i ?_⟩
  have c := (w i).dvd_iff.mpr (by rw [m₂];exact dvd_zero _)
  rw [e,not_not.mp m₁,zero_add,Nat.cast_mul]
  exact mul_dvd_mul_left _ c

end DGraph

end
end Xu
