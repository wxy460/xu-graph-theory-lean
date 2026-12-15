import XuGraph.Chapter04.CheckHeight15Small
import XuGraph.Chapter04.CheckHeight15x7p00
import XuGraph.Chapter04.CheckHeight15x7p01
import XuGraph.Chapter04.CheckHeight15x7p02
import XuGraph.Chapter04.CheckHeight15x8p00
import XuGraph.Chapter04.CheckHeight15x8p01
import XuGraph.Chapter04.CheckHeight15x8p02
import XuGraph.Chapter04.CheckHeight15x8p03
import XuGraph.Chapter04.CheckHeight15x8p04
import XuGraph.Chapter04.CheckHeight15x8p05
import XuGraph.Chapter04.CheckHeight15x8p06
import XuGraph.Chapter04.CheckHeight15x8p07

namespace Xu.Tiling.LevelSearch.Reduced
set_option maxHeartbeats 200000000
set_option maxRecDepth 32768
set_option Elab.async false

theorem result15_1 : Enough unequal 15 1 ∧ (graphs 15 1).length = 0 :=
  summary (k := 0) (by decide) (by decide) (by decide) <|
  cover15_1_00 <|
  stop (by decide +kernel)

theorem result15_2 : Enough unequal 15 2 ∧ (graphs 15 2).length = 0 :=
  summary (k := 0) (by decide) (by decide) (by decide) <|
  cover15_2_00 <|
  stop (by decide +kernel)

theorem result15_3 : Enough unequal 15 3 ∧ (graphs 15 3).length = 0 :=
  summary (k := 0) (by decide) (by decide) (by decide) <|
  cover15_3_00 <|
  stop (by decide +kernel)

theorem result15_4 : Enough unequal 15 4 ∧ (graphs 15 4).length = 0 :=
  summary (k := 0) (by decide) (by decide) (by decide) <|
  cover15_4_00 <|
  stop (by decide +kernel)

theorem result15_5 : Enough unequal 15 5 ∧ (graphs 15 5).length = 0 :=
  summary (k := 0) (by decide) (by decide) (by decide) <|
  cover15_5_00 <|
  stop (by decide +kernel)

theorem result15_6 : Enough unequal 15 6 ∧ (graphs 15 6).length = 250 :=
  summary (k := 0) (by decide) (by decide) (by decide) <|
  cover15_6_00 <|
  stop (by decide +kernel)

theorem result15_7 : Enough unequal 15 7 ∧ (graphs 15 7).length = 13067 :=
  summary (k := 0) (by decide) (by decide) (by decide) <|
  cover15_7_00 <|
  cover15_7_01 <|
  cover15_7_02 <|
  stop (by decide +kernel)

theorem result15_8 : Enough unequal 15 8 ∧ (graphs 15 8).length = 44608 :=
  summary (k := 1) (by decide) (by decide) (by decide) <|
  cover15_8_00 <|
  cover15_8_01 <|
  cover15_8_02 <|
  cover15_8_03 <|
  cover15_8_04 <|
  cover15_8_05 <|
  cover15_8_06 <|
  cover15_8_07 <|
  stop (by decide +kernel)

theorem avoid15 : Eliminated 15 := by
  intro j h k
  have y : j ≤ 8 := by omega
  interval_cases j
  · exact result15_1.1
  · exact result15_2.1
  · exact result15_3.1
  · exact result15_4.1
  · exact result15_5.1
  · exact result15_6.1
  · exact result15_7.1
  · exact result15_8.1

end Xu.Tiling.LevelSearch.Reduced
