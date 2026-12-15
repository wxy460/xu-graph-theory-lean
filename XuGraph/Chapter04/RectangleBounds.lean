import XuGraph.Chapter04.NineRectangles
import XuGraph.Chapter04.TenRectangles

namespace Xu.Tiling
open LevelSearch

namespace Squared

theorem eleven {I : Type} [Fintype I] {R : Squared I} (h : R.IsSquare) (p : R.Perfect) :
    11 ≤ R.order := by
  have l := nine p
  have b : R.order ≠ 9 := fun u => Nine.not_square p u h
  have c : R.order ≠ 10 := fun u => Ten.not_square p u h
  omega

theorem first_two : ∀ q ∈ table42.take 2,
    Count q.1 q.2 (fun R => R.Perfect ∧ R.Simple) := by
  intro q h
  change q ∈ [(9,2),(10,6)] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact Nine.count
  exact Ten.count

end Squared

namespace LevelSearch

def validY (options : List Bands) :=
  options.filter fun a => options.any fun b => compatible a b

theorem first_pairs : (validY Nine.candidates).length = 8 ∧
    (validY Ten.candidates).length = 24 := by decide +kernel

end LevelSearch

end Xu.Tiling
