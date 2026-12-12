import XuGraph.Chapter03.FreeSegment

namespace Xu
open Set
noncomputable section
namespace Clear

def bend (w : ℂ) : ℂ := w + (‖w‖ : ℂ)

theorem bend_pos (w : ℂ) (h : w ≠ -(‖w‖ : ℂ)) : 0 < (bend w).re := by
  simp only [bend,Complex.add_re,Complex.ofReal_re]
  have lo := (abs_le.mp (Complex.abs_re_le_norm w)).1
  by_contra! k
  have e : w.re = -‖w‖ := by linarith
  have q := Complex.sq_norm w
  rw [Complex.normSq_apply,e] at q
  have i : w.im = 0 := by nlinarith [sq_nonneg w.im]
  exact h (Complex.ext (by simpa using e) (by simpa using i))

theorem bend_mul (u : ℂ) : (‖u‖-u.re)*(bend u).re = u.im^2 := by
  simp only [bend,Complex.add_re,Complex.ofReal_re]
  nlinarith [Complex.sq_norm u,Complex.normSq_apply u]

theorem bend_inj {u w : ℂ} (h : 0 < (bend u).re) (e : bend u = bend w) : u = w := by
  have i : u.im = w.im := by simpa [bend] using congrArg Complex.im e
  have a := bend_mul w
  rw [← i,← e,← bend_mul u] at a
  have b := mul_right_cancel₀ h.ne' a
  have r := congrArg Complex.re e
  simp only [bend,Complex.add_re,Complex.ofReal_re] at r
  exact Complex.ext (by linarith) i

def ratio (p q z : ℂ) := (z-p)/(z-q)

theorem segment_of_ratio {p q z : ℂ} {c : ℝ} (n : z ≠ q) (g : 0 ≤ c)
    (h : ratio p q z = -(c : ℂ)) : z ∈ segment ℝ p q := by
  have a := (div_eq_iff (sub_ne_zero.mpr n)).mp h
  have v : (0 : ℝ) < 1+c := by linarith
  have k : (1 : ℂ)+c ≠ 0 := by exact_mod_cast v.ne'
  apply (segment_eq_image_lineMap ℝ p q).superset
  refine ⟨c/(1+c),⟨div_nonneg g v.le,(div_le_one v).mpr (by linarith)⟩,?_⟩
  rw [AffineMap.lineMap_apply_module]
  erw [Complex.real_smul,Complex.real_smul]
  push_cast
  field_simp
  linear_combination -a

theorem ratio_inj {p q z w : ℂ} (n : p ≠ q) (a : z ≠ q) (b : w ≠ q)
    (h : ratio p q z = ratio p q w) : z = w := by
  have e := (div_eq_div_iff (sub_ne_zero.mpr a) (sub_ne_zero.mpr b)).mp h
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (z-w)*(p-q) = 0 by linear_combination e)).resolve_right
  exact sub_ne_zero.mpr n

def openAt (p q : ℂ) := bend ∘ ratio p q

theorem openAt_self (p q : ℂ) : openAt p q p = 0 := by simp [openAt,bend,ratio]

variable {p q z : ℂ} {K : Set ℂ} (h : Clear K p q)
include h

theorem away (m : z ∈ K) : z ≠ q := by
  rintro rfl
  exact h.1 (h.2 _ (right_mem_segment _ _ _) m).symm

theorem positive (m : z ∈ K) (n : z ≠ p) : 0 < (openAt p q z).re :=
  bend_pos _ (fun k => n (h.2 z (segment_of_ratio (h.away m) (norm_nonneg _) k) m))

theorem injective : InjOn (openAt p q) K := by
  intro z a w b e
  by_cases n : z = p
  · subst z
    by_contra v
    have r := h.positive b (Ne.symm v)
    rw [← e,openAt_self,Complex.zero_re] at r
    exact lt_irrefl _ r
  exact ratio_inj h.1 (h.away a) (h.away b) (bend_inj (h.positive a n) e)

theorem continuous : ContinuousOn (openAt p q) K := by
  have c : ContinuousOn (ratio p q) K :=
    (continuousOn_id.sub continuousOn_const).div (continuousOn_id.sub continuousOn_const)
      (fun _ a => sub_ne_zero.mpr (h.away a))
  exact c.add (Complex.continuous_ofReal.comp_continuousOn c.norm)

end Clear

namespace UGraph.Representation
variable {V E : Type*} {G : UGraph V E} (R : G.PlaneGraph) [Finite V] [Finite E]
include R

theorem right_half (v : V) :
    ∃ T : G.PlaneGraph, T.point v = 0 ∧ ∀ z ∈ T.carrier, z ≠ 0 → 0 < z.re := by
  obtain ⟨T,q,h⟩ := R.accessible v
  refine ⟨T.map _ h.continuous h.injective,Clear.openAt_self _ _,?_⟩
  rw [T.carrier_map]
  rintro _ ⟨z,m,rfl⟩ n
  exact h.positive m (fun e => n (e.symm ▸ Clear.openAt_self _ _))

end UGraph.Representation
end
end Xu
