import XuGraph.Chapter04.SixteenSmall
import XuGraph.Chapter04.SixteenAxis7p00
import XuGraph.Chapter04.SixteenAxis7p01
import XuGraph.Chapter04.SixteenAxis7p02
import XuGraph.Chapter04.SixteenAxis7p03
import XuGraph.Chapter04.SixteenAxis8p00
import XuGraph.Chapter04.SixteenAxis8p01
import XuGraph.Chapter04.SixteenAxis8p02
import XuGraph.Chapter04.SixteenAxis8p03
import XuGraph.Chapter04.SixteenAxis8p04
import XuGraph.Chapter04.SixteenAxis8p05
import XuGraph.Chapter04.SixteenAxis8p06
import XuGraph.Chapter04.SixteenAxis8p07
import XuGraph.Chapter04.SixteenAxis8p08
import XuGraph.Chapter04.SixteenAxis8p09
import XuGraph.Chapter04.SixteenAxis8p10
import XuGraph.Chapter04.SixteenAxis8p11
import XuGraph.Chapter04.SixteenAxis8p12
import XuGraph.Chapter04.SixteenAxis8p13
import XuGraph.Chapter04.SixteenAxis8p14
import XuGraph.Chapter04.SixteenAxis8p15
import XuGraph.Chapter04.SixteenAxis8p16
import XuGraph.Chapter04.SixteenAxis8p17
import XuGraph.Chapter04.SixteenAxis8p18
import XuGraph.Chapter04.SixteenAxis8p19
import XuGraph.Chapter04.SixteenAxis8p20
import XuGraph.Chapter04.SixteenAxis8p21
import XuGraph.Chapter04.SixteenAxis8p22
import XuGraph.Chapter04.SixteenAxis8p23
import XuGraph.Chapter04.SixteenAxis8p24
import XuGraph.Chapter04.SixteenAxis8p25
import XuGraph.Chapter04.SixteenAxis8p26
import XuGraph.Chapter04.SixteenAxis8p27
import XuGraph.Chapter04.SixteenAxis8p28
import XuGraph.Chapter04.SixteenAxis8p29
import XuGraph.Chapter04.SixteenAxis8p30
import XuGraph.Chapter04.SixteenAxis8p31
import XuGraph.Chapter04.SixteenAxis8p32
import XuGraph.Chapter04.SixteenAxis8p33
import XuGraph.Chapter04.SixteenAxis8p34
import XuGraph.Chapter04.SixteenAxis9p00
import XuGraph.Chapter04.SixteenAxis9p01
import XuGraph.Chapter04.SixteenAxis9p02
import XuGraph.Chapter04.SixteenAxis9p03
import XuGraph.Chapter04.SixteenAxis9p04
import XuGraph.Chapter04.SixteenAxis9p05
import XuGraph.Chapter04.SixteenAxis9p06
import XuGraph.Chapter04.SixteenAxis9p07
import XuGraph.Chapter04.SixteenAxis9p08
import XuGraph.Chapter04.SixteenAxis9p09
import XuGraph.Chapter04.SixteenAxis9p10
import XuGraph.Chapter04.SixteenAxis9p11
import XuGraph.Chapter04.SixteenAxis9p12
import XuGraph.Chapter04.SixteenAxis9p13
import XuGraph.Chapter04.SixteenAxis9p14
import XuGraph.Chapter04.SixteenAxis9p15
import XuGraph.Chapter04.SixteenAxis9p16
import XuGraph.Chapter04.SixteenAxis9p17
import XuGraph.Chapter04.SixteenAxis9p18
import XuGraph.Chapter04.SixteenAxis9p19
import XuGraph.Chapter04.SixteenAxis9p20
import XuGraph.Chapter04.SixteenAxis9p21
import XuGraph.Chapter04.SixteenAxis9p22
import XuGraph.Chapter04.SixteenAxis9p23
import XuGraph.Chapter04.SixteenAxis9p24
import XuGraph.Chapter04.SixteenAxis9p25
import XuGraph.Chapter04.SixteenAxis9p26
import XuGraph.Chapter04.SixteenAxis9p27
import XuGraph.Chapter04.SixteenAxis9p28
import XuGraph.Chapter04.SixteenAxis9p29
import XuGraph.Chapter04.SixteenAxis9p30
import XuGraph.Chapter04.SixteenAxis9p31
import XuGraph.Chapter04.SixteenAxis9p32
import XuGraph.Chapter04.SixteenAxis9p33
import XuGraph.Chapter04.SixteenAxis9p34
import XuGraph.Chapter04.SixteenAxis10p00
import XuGraph.Chapter04.SixteenAxis10p01
import XuGraph.Chapter04.SixteenAxis10p02

namespace Xu.Tiling.Sixteen
open LevelSearch LevelSearch.Reduced LevelSearch.AxisIndex

set_option maxHeartbeats 230000000
set_option maxRecDepth 32768
set_option Elab.async false

theorem result16_1 : Found passes 16 1 ∧ (selected 16 1).length = 0 :=
  Quick.summary (by decide) (by decide) <|
  Quick.join (r := 0) (s := 0) (k := 0) (d := 0) (e := 0) (by decide) (
  cover16_1_01 <|
  Quick.stop (by decide +kernel)) <|
  Quick.done (by decide +kernel)

theorem result16_2 : Found passes 16 2 ∧ (selected 16 2).length = 0 :=
  Quick.summary (by decide) (by decide) <|
  Quick.join (r := 0) (s := 0) (k := 0) (d := 0) (e := 0) (by decide) (
  cover16_2_01 <|
  Quick.stop (by decide +kernel)) <|
  Quick.done (by decide +kernel)

theorem result16_3 : Found passes 16 3 ∧ (selected 16 3).length = 0 :=
  Quick.summary (by decide) (by decide) <|
  Quick.join (r := 0) (s := 0) (k := 0) (d := 0) (e := 0) (by decide) (
  cover16_3_01 <|
  Quick.stop (by decide +kernel)) <|
  Quick.done (by decide +kernel)

theorem result16_4 : Found passes 16 4 ∧ (selected 16 4).length = 0 :=
  Quick.summary (by decide) (by decide) <|
  Quick.join (r := 0) (s := 0) (k := 0) (d := 0) (e := 0) (by decide) (
  cover16_4_01 <|
  Quick.stop (by decide +kernel)) <|
  Quick.done (by decide +kernel)

theorem result16_5 : Found passes 16 5 ∧ (selected 16 5).length = 0 :=
  Quick.summary (by decide) (by decide) <|
  Quick.join (r := 0) (s := 0) (k := 0) (d := 0) (e := 0) (by decide) (
  cover16_5_01 <|
  Quick.stop (by decide +kernel)) <|
  Quick.done (by decide +kernel)

theorem result16_6 : Found passes 16 6 ∧ (selected 16 6).length = 69 :=
  Quick.summary (by decide) (by decide) <|
  Quick.join (r := 0) (s := 105) (k := 0) (d := 69) (e := 0) (by decide) (
  cover16_6_01 <|
  Quick.stop (by decide +kernel)) <|
  Quick.done (by decide +kernel)

theorem result16_7 : Found passes 16 7 ∧ (selected 16 7).length = 9441 :=
  Quick.summary (by decide) (by decide) <|
  Quick.join (r := 0) (s := 555) (k := 0) (d := 9441) (e := 0) (by decide) (
  cover16_7_01 <|
  cover16_7_02 <|
  cover16_7_03 <|
  cover16_7_04 <|
  Quick.stop (by decide +kernel)) <|
  Quick.done (by decide +kernel)

theorem result16_8 : Found passes 16 8 ∧ (selected 16 8).length = 89264 :=
  Quick.summary (by decide) (by decide) <|
  Quick.join (r := 0) (s := 65) (k := 1) (d := 17863) (e := 71401) (by decide) (
  cover16_8_01 <|
  cover16_8_02 <|
  cover16_8_03 <|
  cover16_8_04 <|
  cover16_8_05 <|
  cover16_8_06 <|
  cover16_8_07 <|
  Quick.stop (by decide +kernel)) <|
  Quick.join (r := 65) (s := 40) (k := 1) (d := 16544) (e := 54857) (by decide) (
  cover16_8_08 <|
  cover16_8_09 <|
  cover16_8_10 <|
  cover16_8_11 <|
  cover16_8_12 <|
  cover16_8_13 <|
  Quick.stop (by decide +kernel)) <|
  Quick.join (r := 105) (s := 58) (k := 1) (d := 17655) (e := 37202) (by decide) (
  cover16_8_14 <|
  cover16_8_15 <|
  cover16_8_16 <|
  cover16_8_17 <|
  cover16_8_18 <|
  cover16_8_19 <|
  cover16_8_20 <|
  Quick.stop (by decide +kernel)) <|
  Quick.join (r := 163) (s := 30) (k := 1) (d := 17961) (e := 19241) (by decide) (
  cover16_8_21 <|
  cover16_8_22 <|
  cover16_8_23 <|
  cover16_8_24 <|
  cover16_8_25 <|
  cover16_8_26 <|
  cover16_8_27 <|
  Quick.stop (by decide +kernel)) <|
  Quick.join (r := 193) (s := 45) (k := 1) (d := 17907) (e := 1334) (by decide) (
  cover16_8_28 <|
  cover16_8_29 <|
  cover16_8_30 <|
  cover16_8_31 <|
  cover16_8_32 <|
  cover16_8_33 <|
  cover16_8_34 <|
  Quick.stop (by decide +kernel)) <|
  Quick.join (r := 238) (s := 12) (k := 0) (d := 1334) (e := 0) (by decide) (
  cover16_8_35 <|
  Quick.stop (by decide +kernel)) <|
  Quick.done (by decide +kernel)

theorem result16_9 : Found passes 16 9 ∧ (selected 16 9).length = 92477 :=
  Quick.summary (by decide) (by decide) <|
  Quick.join (r := 0) (s := 3) (k := 2) (d := 15839) (e := 76638) (by decide) (
  cover16_9_01 <|
  cover16_9_02 <|
  cover16_9_03 <|
  cover16_9_04 <|
  cover16_9_05 <|
  cover16_9_06 <|
  Quick.stop (by decide +kernel)) <|
  Quick.join (r := 3) (s := 4) (k := 2) (d := 15365) (e := 61273) (by decide) (
  cover16_9_07 <|
  cover16_9_08 <|
  cover16_9_09 <|
  cover16_9_10 <|
  cover16_9_11 <|
  cover16_9_12 <|
  Quick.stop (by decide +kernel)) <|
  Quick.join (r := 7) (s := 11) (k := 2) (d := 14389) (e := 46884) (by decide) (
  cover16_9_13 <|
  cover16_9_14 <|
  cover16_9_15 <|
  cover16_9_16 <|
  cover16_9_17 <|
  Quick.stop (by decide +kernel)) <|
  Quick.join (r := 18) (s := 4) (k := 2) (d := 15498) (e := 31386) (by decide) (
  cover16_9_18 <|
  cover16_9_19 <|
  cover16_9_20 <|
  cover16_9_21 <|
  cover16_9_22 <|
  cover16_9_23 <|
  Quick.stop (by decide +kernel)) <|
  Quick.join (r := 22) (s := 12) (k := 2) (d := 15115) (e := 16271) (by decide) (
  cover16_9_24 <|
  cover16_9_25 <|
  cover16_9_26 <|
  cover16_9_27 <|
  cover16_9_28 <|
  cover16_9_29 <|
  Quick.stop (by decide +kernel)) <|
  Quick.join (r := 34) (s := 9) (k := 2) (d := 16271) (e := 0) (by decide) (
  cover16_9_30 <|
  cover16_9_31 <|
  cover16_9_32 <|
  cover16_9_33 <|
  cover16_9_34 <|
  cover16_9_35 <|
  Quick.stop (by decide +kernel)) <|
  Quick.done (by decide +kernel)

theorem result16_10 : Found passes 16 10 ∧ (selected 16 10).length = 7143 :=
  Quick.summary (by decide) (by decide) <|
  Quick.join (r := 0) (s := 3) (k := 3) (d := 7143) (e := 0) (by decide) (
  cover16_10_01 <|
  cover16_10_02 <|
  cover16_10_03 <|
  Quick.stop (by decide +kernel)) <|
  Quick.done (by decide +kernel)

theorem scanned : Oriented file 16 10275 := by
  intro j h k
  have y : j ≤ 10 := by omega
  interval_cases j
  · exact result16_1.1
  · exact result16_2.1
  · exact result16_3.1
  · exact result16_4.1
  · exact result16_5.1
  · exact result16_6.1
  · exact result16_7.1
  · exact result16_8.1
  · exact result16_9.1
  · exact result16_10.1

end Xu.Tiling.Sixteen
