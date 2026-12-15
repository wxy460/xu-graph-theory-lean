import XuGraph.Chapter04.FifteenSmall
import XuGraph.Chapter04.FifteenAxis7p00
import XuGraph.Chapter04.FifteenAxis7p01
import XuGraph.Chapter04.FifteenAxis7p02
import XuGraph.Chapter04.FifteenAxis7p03
import XuGraph.Chapter04.FifteenAxis7p04
import XuGraph.Chapter04.FifteenAxis8p00
import XuGraph.Chapter04.FifteenAxis8p01
import XuGraph.Chapter04.FifteenAxis8p02
import XuGraph.Chapter04.FifteenAxis8p03
import XuGraph.Chapter04.FifteenAxis8p04
import XuGraph.Chapter04.FifteenAxis8p05
import XuGraph.Chapter04.FifteenAxis8p06
import XuGraph.Chapter04.FifteenAxis8p07
import XuGraph.Chapter04.FifteenAxis8p08
import XuGraph.Chapter04.FifteenAxis8p09
import XuGraph.Chapter04.FifteenAxis8p10
import XuGraph.Chapter04.FifteenAxis8p11
import XuGraph.Chapter04.FifteenAxis8p12
import XuGraph.Chapter04.FifteenAxis8p13
import XuGraph.Chapter04.FifteenAxis8p14
import XuGraph.Chapter04.FifteenAxis8p15
import XuGraph.Chapter04.FifteenAxis9p00
import XuGraph.Chapter04.FifteenAxis9p01
import XuGraph.Chapter04.FifteenAxis9p02
import XuGraph.Chapter04.FifteenAxis9p03
import XuGraph.Chapter04.FifteenAxis9p04

namespace Xu.Tiling.Fifteen
open LevelSearch LevelSearch.Reduced LevelSearch.AxisIndex

set_option maxHeartbeats 230000000
set_option maxRecDepth 32768
set_option Elab.async false

theorem result15_1 : Enough passes 15 1 ∧ (graphs 15 1).length = 0 :=
  summary (k := 0) (by decide) (by decide) (by decide) <|
  cover15_1_00 <|
  stop (by decide +kernel)

theorem result15_2 : Enough passes 15 2 ∧ (graphs 15 2).length = 0 :=
  summary (k := 0) (by decide) (by decide) (by decide) <|
  cover15_2_00 <|
  stop (by decide +kernel)

theorem result15_3 : Enough passes 15 3 ∧ (graphs 15 3).length = 0 :=
  summary (k := 0) (by decide) (by decide) (by decide) <|
  cover15_3_00 <|
  stop (by decide +kernel)

theorem result15_4 : Enough passes 15 4 ∧ (graphs 15 4).length = 0 :=
  summary (k := 0) (by decide) (by decide) (by decide) <|
  cover15_4_00 <|
  stop (by decide +kernel)

theorem result15_5 : Enough passes 15 5 ∧ (graphs 15 5).length = 0 :=
  summary (k := 0) (by decide) (by decide) (by decide) <|
  cover15_5_00 <|
  stop (by decide +kernel)

theorem result15_6 : Enough passes 15 6 ∧ (graphs 15 6).length = 250 :=
  summary (k := 0) (by decide) (by decide) (by decide) <|
  cover15_6_00 <|
  stop (by decide +kernel)

theorem result15_7 : Enough passes 15 7 ∧ (graphs 15 7).length = 13067 :=
  summary (k := 0) (by decide) (by decide) (by decide) <|
  cover15_7_00 <|
  cover15_7_01 <|
  cover15_7_02 <|
  cover15_7_03 <|
  cover15_7_04 <|
  stop (by decide +kernel)

theorem result15_8 : Enough passes 15 8 ∧ (graphs 15 8).length = 44608 :=
  summary (k := 1) (by decide) (by decide) (by decide) <|
  cover15_8_00 <|
  cover15_8_01 <|
  cover15_8_02 <|
  cover15_8_03 <|
  cover15_8_04 <|
  cover15_8_05 <|
  cover15_8_06 <|
  cover15_8_07 <|
  cover15_8_08 <|
  cover15_8_09 <|
  cover15_8_10 <|
  cover15_8_11 <|
  cover15_8_12 <|
  cover15_8_13 <|
  cover15_8_14 <|
  cover15_8_15 <|
  stop (by decide +kernel)

theorem result15_9 : Enough passes 15 9 ∧ (graphs 15 9).length = 11775 :=
  summary (k := 2) (by decide) (by decide) (by decide) <|
  cover15_9_00 <|
  cover15_9_01 <|
  cover15_9_02 <|
  cover15_9_03 <|
  cover15_9_04 <|
  stop (by decide +kernel)

theorem scanned : Full file 15 2873 := by
  intro j h k
  have y : j ≤ 9 := by omega
  interval_cases j
  · exact result15_1.1
  · exact result15_2.1
  · exact result15_3.1
  · exact result15_4.1
  · exact result15_5.1
  · exact result15_6.1
  · exact result15_7.1
  · exact result15_8.1
  · exact result15_9.1

end Xu.Tiling.Fifteen
