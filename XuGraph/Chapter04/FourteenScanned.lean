import XuGraph.Chapter04.FourteenSmall
import XuGraph.Chapter04.FourteenAxis7p00
import XuGraph.Chapter04.FourteenAxis7p01
import XuGraph.Chapter04.FourteenAxis7p02
import XuGraph.Chapter04.FourteenAxis8p00
import XuGraph.Chapter04.FourteenAxis8p01
import XuGraph.Chapter04.FourteenAxis8p02
import XuGraph.Chapter04.FourteenAxis9p00

namespace Xu.Tiling.Fourteen
open LevelSearch LevelSearch.Reduced LevelSearch.AxisIndex

set_option maxHeartbeats 230000000
set_option maxRecDepth 32768
set_option Elab.async false

theorem result14_1 : Enough passes 14 1 ∧ (graphs 14 1).length = 0 :=
  summary (k := 0) (by decide) (by decide) (by decide) <|
  cover14_1_00 <|
  stop (by decide +kernel)

theorem result14_2 : Enough passes 14 2 ∧ (graphs 14 2).length = 0 :=
  summary (k := 0) (by decide) (by decide) (by decide) <|
  cover14_2_00 <|
  stop (by decide +kernel)

theorem result14_3 : Enough passes 14 3 ∧ (graphs 14 3).length = 0 :=
  summary (k := 0) (by decide) (by decide) (by decide) <|
  cover14_3_00 <|
  stop (by decide +kernel)

theorem result14_4 : Enough passes 14 4 ∧ (graphs 14 4).length = 0 :=
  summary (k := 0) (by decide) (by decide) (by decide) <|
  cover14_4_00 <|
  stop (by decide +kernel)

theorem result14_5 : Enough passes 14 5 ∧ (graphs 14 5).length = 1 :=
  summary (k := 0) (by decide) (by decide) (by decide) <|
  cover14_5_00 <|
  stop (by decide +kernel)

theorem result14_6 : Enough passes 14 6 ∧ (graphs 14 6).length = 441 :=
  summary (k := 0) (by decide) (by decide) (by decide) <|
  cover14_6_00 <|
  stop (by decide +kernel)

theorem result14_7 : Enough passes 14 7 ∧ (graphs 14 7).length = 7835 :=
  summary (k := 0) (by decide) (by decide) (by decide) <|
  cover14_7_00 <|
  cover14_7_01 <|
  cover14_7_02 <|
  stop (by decide +kernel)

theorem result14_8 : Enough passes 14 8 ∧ (graphs 14 8).length = 7930 :=
  summary (k := 1) (by decide) (by decide) (by decide) <|
  cover14_8_00 <|
  cover14_8_01 <|
  cover14_8_02 <|
  stop (by decide +kernel)

theorem result14_9 : Enough passes 14 9 ∧ (graphs 14 9).length = 256 :=
  summary (k := 0) (by decide) (by decide) (by decide) <|
  cover14_9_00 <|
  stop (by decide +kernel)

theorem scanned : Full file 14 792 := by
  intro j h k
  have y : j ≤ 9 := by omega
  interval_cases j
  · exact result14_1.1
  · exact result14_2.1
  · exact result14_3.1
  · exact result14_4.1
  · exact result14_5.1
  · exact result14_6.1
  · exact result14_7.1
  · exact result14_8.1
  · exact result14_9.1

end Xu.Tiling.Fourteen
