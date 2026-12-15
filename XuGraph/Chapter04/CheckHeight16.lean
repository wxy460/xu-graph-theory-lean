import XuGraph.Chapter04.CheckHeight16Small
import XuGraph.Chapter04.CheckHeight16x7p00
import XuGraph.Chapter04.CheckHeight16x7p01
import XuGraph.Chapter04.CheckHeight16x7p02
import XuGraph.Chapter04.CheckHeight16x8p00
import XuGraph.Chapter04.CheckHeight16x8p01
import XuGraph.Chapter04.CheckHeight16x8p02
import XuGraph.Chapter04.CheckHeight16x8p03
import XuGraph.Chapter04.CheckHeight16x8p04
import XuGraph.Chapter04.CheckHeight16x8p05
import XuGraph.Chapter04.CheckHeight16x8p06
import XuGraph.Chapter04.CheckHeight16x8p07
import XuGraph.Chapter04.CheckHeight16x8p08
import XuGraph.Chapter04.CheckHeight16x8p09
import XuGraph.Chapter04.CheckHeight16x8p10
import XuGraph.Chapter04.CheckHeight16x8p11
import XuGraph.Chapter04.CheckHeight16x8p12
import XuGraph.Chapter04.CheckHeight16x8p13
import XuGraph.Chapter04.CheckHeight16x8p14
import XuGraph.Chapter04.CheckHeight16x8p15
import XuGraph.Chapter04.CheckHeight16x8p16
import XuGraph.Chapter04.CheckHeight16x8p17
import XuGraph.Chapter04.CheckHeight16x8p18
import XuGraph.Chapter04.CheckHeight16x8p19
import XuGraph.Chapter04.CheckHeight16x8p20
import XuGraph.Chapter04.CheckHeight16x8p21
import XuGraph.Chapter04.CheckHeight16x8p22
import XuGraph.Chapter04.CheckHeight16x8p23
import XuGraph.Chapter04.CheckHeight16x8p24
import XuGraph.Chapter04.CheckHeight16x8p25

namespace Xu.Tiling.LevelSearch.Reduced
set_option maxHeartbeats 200000000
set_option maxRecDepth 32768
set_option Elab.async false

theorem result16_1 : Enough unequal 16 1 ∧ (graphs 16 1).length = 0 :=
  summary (k := 0) (by decide) (by decide) (by decide) <|
  cover16_1_00 <|
  stop (by decide +kernel)

theorem result16_2 : Enough unequal 16 2 ∧ (graphs 16 2).length = 0 :=
  summary (k := 0) (by decide) (by decide) (by decide) <|
  cover16_2_00 <|
  stop (by decide +kernel)

theorem result16_3 : Enough unequal 16 3 ∧ (graphs 16 3).length = 0 :=
  summary (k := 0) (by decide) (by decide) (by decide) <|
  cover16_3_00 <|
  stop (by decide +kernel)

theorem result16_4 : Enough unequal 16 4 ∧ (graphs 16 4).length = 0 :=
  summary (k := 0) (by decide) (by decide) (by decide) <|
  cover16_4_00 <|
  stop (by decide +kernel)

theorem result16_5 : Enough unequal 16 5 ∧ (graphs 16 5).length = 0 :=
  summary (k := 0) (by decide) (by decide) (by decide) <|
  cover16_5_00 <|
  stop (by decide +kernel)

theorem result16_6 : Enough unequal 16 6 ∧ (graphs 16 6).length = 108 :=
  summary (k := 0) (by decide) (by decide) (by decide) <|
  cover16_6_00 <|
  stop (by decide +kernel)

theorem result16_7 : Enough unequal 16 7 ∧ (graphs 16 7).length = 15489 :=
  summary (k := 0) (by decide) (by decide) (by decide) <|
  cover16_7_00 <|
  cover16_7_01 <|
  cover16_7_02 <|
  stop (by decide +kernel)

theorem result16_8 : Enough unequal 16 8 ∧ (graphs 16 8).length = 143340 :=
  summary (k := 1) (by decide) (by decide) (by decide) <|
  cover16_8_00 <|
  cover16_8_01 <|
  cover16_8_02 <|
  cover16_8_03 <|
  cover16_8_04 <|
  cover16_8_05 <|
  cover16_8_06 <|
  cover16_8_07 <|
  cover16_8_08 <|
  cover16_8_09 <|
  cover16_8_10 <|
  cover16_8_11 <|
  cover16_8_12 <|
  cover16_8_13 <|
  cover16_8_14 <|
  cover16_8_15 <|
  cover16_8_16 <|
  cover16_8_17 <|
  cover16_8_18 <|
  cover16_8_19 <|
  cover16_8_20 <|
  cover16_8_21 <|
  cover16_8_22 <|
  cover16_8_23 <|
  cover16_8_24 <|
  cover16_8_25 <|
  stop (by decide +kernel)

theorem avoid16 : Eliminated 16 := by
  intro j h k
  have y : j ≤ 8 := by omega
  interval_cases j
  · exact result16_1.1
  · exact result16_2.1
  · exact result16_3.1
  · exact result16_4.1
  · exact result16_5.1
  · exact result16_6.1
  · exact result16_7.1
  · exact result16_8.1

end Xu.Tiling.LevelSearch.Reduced
