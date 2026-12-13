import XuGraph.Chapter06.ModFlow
import XuGraph.Chapter06.ImbalancePath

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {D H : DGraph V E} {k m : ℕ}
  {x y z : V} {e a : E} {f g : E → ℤ}

namespace DGraph
variable [Fintype E] [DecidableEq V] [Fintype V]

def loss (D : DGraph V E) (f : E → ℤ) := ∑ x, |D.netFlux f x|

theorem loss_nonneg (D : DGraph V E) (f : E → ℤ) : 0 ≤ D.loss f :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem loss_rev [DecidableEq E] (D : DGraph V E) (B : Finset E) (f : E → ℤ) :
    (D.reverseEdges B).loss (revise B f) = D.loss f := by
  simp only [loss,netFlux_rev]

theorem ModFlow.drop [DecidableEq E] (h : D.ModFlow k f) (i : 0 < D.netFlux f x)
    (j : D.netFlux f y < 0) (p : D.DirectedWalk x y) (t : p.Trail) :
    D.loss (lessPath f p k) = D.loss f - k - k := by
  have u := Int.le_of_dvd i (h x)
  have w := Int.le_of_dvd (neg_pos.mpr j) (dvd_neg.mpr (h y))
  have n : x ≠ y := by rintro rfl;omega
  have q (v : V) : |D.netFlux (lessPath f p k) v| =
      |D.netFlux f v| - (if x = v then (k : ℤ) else 0) - (if y = v then (k : ℤ) else 0) := by
    rw [lessPath_formula p t v]
    by_cases a : x = v
    · subst v
      rw [if_pos rfl,if_neg n.symm,abs_of_pos i,abs_of_nonneg (by omega)]
      omega
    by_cases b : y = v
    · subst v
      rw [if_neg n,if_pos rfl,abs_of_neg j,abs_of_nonpos (by omega)]
      omega
    simp [a,b]
  simp [loss,q,sum_sub_distrib]

theorem ModFlow.decrease (h : D.ModFlow k f) (b : ∀ e, |f e| < (k : ℤ))
    (a : ∀ e, 0 ≤ f e) (n : ¬D.IntegerFlow f) :
    ∃ g, Congruent k f g ∧ (∀ e, |g e| < (k : ℤ)) ∧ D.loss g = D.loss f - k - k := by
  obtain ⟨x,i⟩ := positive_flux n
  obtain ⟨y,j,p,t,s⟩ := deficit_path a i
  refine ⟨_,?_,?_,h.drop i j p (p.simple_path D.compatible t).1⟩
  · intro e
    rw [Int.modEq_iff_dvd,lessPath]
    split <;> simp
  intro e
  have := abs_lt.mp (b e)
  rw [lessPath,abs_lt]
  by_cases m : e ∈ p.edges
  · rw [if_pos m]
    have := s _ m
    omega
  rw [if_neg m,sub_zero]
  assumption

theorem ModFlow.smaller (h : D.ModFlow k f) (b : ∀ e, |f e| < (k : ℤ))
    (n : ¬D.IntegerFlow f) :
    ∃ g, Congruent k f g ∧ (∀ e, |g e| < (k : ℤ)) ∧ D.loss g = D.loss f - k - k := by
  let B := univ.filter fun i => f i < 0
  have r (i) : revise B f i = |f i| := by
    by_cases j : f i < 0
    · simp [revise,B,j,abs_of_neg j]
    simp [revise,B,j,abs_of_nonneg (le_of_not_gt j)]
  have t : ¬(D.reverseEdges B).IntegerFlow (revise B f) := by
    simpa only [integer_iff,netFlux_rev] using n
  obtain ⟨g,c,l,d⟩ := (h.reverse B).decrease (fun e => by simpa only [r,abs_abs] using b e)
    (fun e => (r e).symm ▸ abs_nonneg (f e)) t
  refine ⟨revise B g,by simpa only [revise_twice] using congr_revise c B,fun e => ?_,?_⟩
  · by_cases m : e ∈ B <;> simpa [revise,m] using l e
  rw [loss_rev] at d
  simpa only [reverse_twice,d] using (D.reverseEdges B).loss_rev B g

end DGraph

end
end Xu
