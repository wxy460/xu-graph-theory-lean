import XuGraph.Chapter04.LevelProjection
import XuGraph.Chapter04.UncutRectangle
import XuGraph.Chapter04.TileCounts

namespace Xu.Tiling
open Finset
noncomputable section
open LevelSearch
variable {E V : Type*} [Fintype E] {R : Squared E} {n m r : ℕ}

namespace LevelSearch

def compatible (a b : Bands) : Bool :=
  a.width * b.width == a.height * b.height &&
    a.intervals.all fun i => b.intervals.any fun j =>
      i.2 * b.height == a.width * j.2

end LevelSearch

namespace Squared
variable {a b : Bands} {d e : ℝ}

theorem Projection.compatible (h : R.Projection a d) (g : R.swap.Projection b e) :
    LevelSearch.compatible a b := by
  have one : d * a.width = e * b.height := h.wide.symm.trans g.high
  have two : d * a.height = e * b.width := h.high.symm.trans g.wide
  have cross (w x y z : ℤ) (s : d * w = e * x) (t : d * y = e * z) : w * z = y * x := by
    have v : d * ((w : ℝ) * z) = d * ((y : ℝ) * x) := by
      rw [← mul_assoc,s,← mul_assoc,t]
      ring
    exact_mod_cast mul_left_cancel₀ h.positive.ne' v
  simp only [LevelSearch.compatible,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.any_eq_true]
  refine ⟨cross _ _ _ _ one two,?_⟩
  intro i hi
  obtain ⟨u,_,r⟩ := h.back i hi
  obtain ⟨j,m,_,t⟩ := g.forward u
  exact ⟨j,m,cross _ _ _ _ (r.symm.trans t) one⟩

theorem Projection.same_scale (h : R.Projection a d) (g : R.swap.Projection b e)
    (l : a.width = b.height) : d = e := by
  have w : 0 < d * a.width := h.wide ▸ R.tiling.wide
  apply mul_right_cancel₀ (right_ne_zero_of_mul w.ne')
  rw [← h.wide, l,← g.high]
  rfl

end Squared
end

end Xu.Tiling
