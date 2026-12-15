import XuGraph.Chapter04.ElevenRectangles
import XuGraph.Chapter04.RectangleBounds

namespace Xu.Tiling.Squared

theorem twelve {I : Type} [Fintype I] {R : Squared I} (h : R.IsSquare) (p : R.Perfect) :
    12 ≤ R.order := by
  have l := eleven h p
  have a : R.order ≠ 11 := fun u => Eleven.not_square p u h
  omega

theorem first_three : ∀ q ∈ table42.take 3,
    Count q.1 q.2 (fun R => R.Perfect ∧ R.Simple) := by
  intro q h
  change q ∈ [(9,2),(10,6),(11,22)] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact Nine.count
  · exact Ten.count
  · exact Eleven.count

end Xu.Tiling.Squared
