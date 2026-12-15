import XuGraph.Chapter04.FourteenScanned
import XuGraph.Chapter04.FifteenScanned
import XuGraph.Chapter04.FourteenClear
import XuGraph.Chapter04.FifteenClear
import XuGraph.Chapter04.FrameCounts
import XuGraph.Chapter04.HeightResult

namespace Xu.Tiling
open LevelSearch.Reduced

def axes_examined (m : ℕ) :=
  expanded m (List.range' 1 ((2*m-4)/3+1))

namespace Fourteen

theorem examined_count : axes_examined 14 = 16463 :=
  expand_cons result14_1.2 <|
  expand_cons result14_2.2 <|
  expand_cons result14_3.2 <|
  expand_cons result14_4.2 <|
  expand_cons result14_5.2 <|
  expand_cons result14_6.2 <|
  expand_cons result14_7.2 <|
  expand_cons result14_8.2 <|
  expand_cons result14_9.2 <|
  expand_nil 14

theorem count : Squared.Count 14 744 (fun R => R.Perfect ∧ R.Simple) :=
  LevelSearch.AxisIndex.exact_count (by decide) scanned cleared Frame.atLeast14

end Fourteen

namespace Fifteen

theorem examined_count : axes_examined 15 = 69700 :=
  expand_cons result15_1.2 <|
  expand_cons result15_2.2 <|
  expand_cons result15_3.2 <|
  expand_cons result15_4.2 <|
  expand_cons result15_5.2 <|
  expand_cons result15_6.2 <|
  expand_cons result15_7.2 <|
  expand_cons result15_8.2 <|
  expand_cons result15_9.2 <|
  expand_nil 15

theorem count : Squared.Count 15 2609 (fun R => R.Perfect ∧ R.Simple) :=
  LevelSearch.AxisIndex.exact_count (by decide) scanned cleared Frame.atLeast15

end Fifteen

namespace Squared

theorem first_seven : ∀ q ∈ table42.take 7,
    Count q.1 q.2 (fun R => R.Perfect ∧ R.Simple) := by
  intro q h
  change q ∈ [(9,2),(10,6),(11,22),(12,67),(13,213),(14,744),(15,2609)] at h
  have a : q ∈ [(9,2),(10,6),(11,22),(12,67),(13,213)] ∨
      q = (14,744) ∨ q = (15,2609) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h ⊢
    tauto
  rcases a with a | rfl | rfl
  · exact first_five q a
  · exact Fourteen.count
  · exact Fifteen.count

end Squared
end Xu.Tiling
