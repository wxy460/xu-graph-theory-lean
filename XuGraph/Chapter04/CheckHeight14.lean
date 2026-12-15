import XuGraph.Chapter04.CheckHeight14Small
import XuGraph.Chapter04.CheckHeight14x7p00
import XuGraph.Chapter04.CheckHeight14x7p01

namespace Xu.Tiling.LevelSearch.Reduced
set_option maxHeartbeats 200000000
set_option maxRecDepth 32768
set_option Elab.async false

theorem result14_1 : Enough unequal 14 1 ∧ (graphs 14 1).length = 0 :=
  summary (k := 0) (by decide) (by decide) (by decide) <|
  cover14_1_00 <|
  stop (by decide +kernel)

theorem result14_2 : Enough unequal 14 2 ∧ (graphs 14 2).length = 0 :=
  summary (k := 0) (by decide) (by decide) (by decide) <|
  cover14_2_00 <|
  stop (by decide +kernel)

theorem result14_3 : Enough unequal 14 3 ∧ (graphs 14 3).length = 0 :=
  summary (k := 0) (by decide) (by decide) (by decide) <|
  cover14_3_00 <|
  stop (by decide +kernel)

theorem result14_4 : Enough unequal 14 4 ∧ (graphs 14 4).length = 0 :=
  summary (k := 0) (by decide) (by decide) (by decide) <|
  cover14_4_00 <|
  stop (by decide +kernel)

theorem result14_5 : Enough unequal 14 5 ∧ (graphs 14 5).length = 1 :=
  summary (k := 0) (by decide) (by decide) (by decide) <|
  cover14_5_00 <|
  stop (by decide +kernel)

theorem result14_6 : Enough unequal 14 6 ∧ (graphs 14 6).length = 441 :=
  summary (k := 0) (by decide) (by decide) (by decide) <|
  cover14_6_00 <|
  stop (by decide +kernel)

theorem result14_7 : Enough unequal 14 7 ∧ (graphs 14 7).length = 7835 :=
  summary (k := 0) (by decide) (by decide) (by decide) <|
  cover14_7_00 <|
  cover14_7_01 <|
  stop (by decide +kernel)

theorem avoid14 : Eliminated 14 := by
  intro j h k
  have y : j ≤ 7 := by omega
  interval_cases j
  · exact result14_1.1
  · exact result14_2.1
  · exact result14_3.1
  · exact result14_4.1
  · exact result14_5.1
  · exact result14_6.1
  · exact result14_7.1

end Xu.Tiling.LevelSearch.Reduced
