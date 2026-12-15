import XuGraph.Chapter04.Thirteen.Runs1p00
import XuGraph.Chapter04.Thirteen.Runs2p00
import XuGraph.Chapter04.Thirteen.Runs3p00
import XuGraph.Chapter04.Thirteen.Runs4p00
import XuGraph.Chapter04.Thirteen.Runs5p00
import XuGraph.Chapter04.Thirteen.Runs6p00
import XuGraph.Chapter04.Thirteen.Runs6p01
import XuGraph.Chapter04.Thirteen.Runs6p02
import XuGraph.Chapter04.Thirteen.Runs6p03
import XuGraph.Chapter04.Thirteen.Runs7p00
import XuGraph.Chapter04.Thirteen.Runs7p01
import XuGraph.Chapter04.Thirteen.Runs7p02
import XuGraph.Chapter04.Thirteen.Runs7p03
import XuGraph.Chapter04.Thirteen.Runs7p04
import XuGraph.Chapter04.Thirteen.Runs7p05
import XuGraph.Chapter04.Thirteen.Runs7p06
import XuGraph.Chapter04.Thirteen.Runs7p07
import XuGraph.Chapter04.Thirteen.Runs7p08
import XuGraph.Chapter04.Thirteen.Runs7p09
import XuGraph.Chapter04.Thirteen.Runs7p10
import XuGraph.Chapter04.Thirteen.Runs7p11
import XuGraph.Chapter04.Thirteen.Runs7p12
import XuGraph.Chapter04.Thirteen.Runs7p13
import XuGraph.Chapter04.Thirteen.Runs7p14
import XuGraph.Chapter04.Thirteen.Runs7p15
import XuGraph.Chapter04.Thirteen.Runs7p16
import XuGraph.Chapter04.Thirteen.Runs7p17
import XuGraph.Chapter04.Thirteen.Runs7p18
import XuGraph.Chapter04.Thirteen.Runs7p19
import XuGraph.Chapter04.Thirteen.Runs7p20
import XuGraph.Chapter04.Thirteen.Runs7p21
import XuGraph.Chapter04.Thirteen.Runs8p00
import XuGraph.Chapter04.Thirteen.Runs8p01
import XuGraph.Chapter04.Thirteen.Runs8p02
import XuGraph.Chapter04.Thirteen.Runs8p03
import XuGraph.Chapter04.Thirteen.Runs8p04

namespace Xu.Tiling.Thirteen
open LevelSearch LevelSearch.Quick
set_option Elab.async false
set_option maxHeartbeats 180000000
set_option maxRecDepth 16384

theorem raw1 : Report kept 13 1 2 0 0 0 := by
  exact
    advance (e := 0) (by decide) checked1_0 <|
    stop (by decide +kernel)

theorem raw2 : Report kept 13 2 2 0 0 0 := by
  exact
    advance (e := 0) (by decide) checked2_0 <|
    stop (by decide +kernel)

theorem raw3 : Report kept 13 3 2 0 0 0 := by
  exact
    advance (e := 0) (by decide) checked3_0 <|
    stop (by decide +kernel)

theorem raw4 : Report kept 13 4 2 0 0 0 := by
  exact
    advance (e := 0) (by decide) checked4_0 <|
    stop (by decide +kernel)

theorem raw5 : Report kept 13 5 2 2 0 76 := by
  exact
    advance (e := 64) (by decide) checked5_0 <|
    advance (e := 0) (by decide) checked5_88 <|
    stop (by decide +kernel)

theorem raw6 : Report kept 13 6 2 2 0 22396 := by
  exact
    advance (e := 21616) (by decide) checked6_0 <|
    advance (e := 20831) (by decide) checked6_34 <|
    advance (e := 20050) (by decide) checked6_61 <|
    advance (e := 19260) (by decide) checked6_77 <|
    advance (e := 18473) (by decide) checked6_111 <|
    advance (e := 17717) (by decide) checked6_130 <|
    advance (e := 16913) (by decide) checked6_156 <|
    advance (e := 16107) (by decide) checked6_169 <|
    advance (e := 15307) (by decide) checked6_195 <|
    advance (e := 14507) (by decide) checked6_222 <|
    advance (e := 13730) (by decide) checked6_247 <|
    advance (e := 12943) (by decide) checked6_268 <|
    advance (e := 12169) (by decide) checked6_286 <|
    advance (e := 11365) (by decide) checked6_315 <|
    advance (e := 10572) (by decide) checked6_333 <|
    advance (e := 9783) (by decide) checked6_361 <|
    advance (e := 8994) (by decide) checked6_378 <|
    advance (e := 8194) (by decide) checked6_419 <|
    advance (e := 7384) (by decide) checked6_443 <|
    advance (e := 6581) (by decide) checked6_473 <|
    advance (e := 5815) (by decide) checked6_495 <|
    advance (e := 5021) (by decide) checked6_526 <|
    advance (e := 4237) (by decide) checked6_552 <|
    advance (e := 3438) (by decide) checked6_580 <|
    advance (e := 2669) (by decide) checked6_619 <|
    advance (e := 1882) (by decide) checked6_650 <|
    advance (e := 1137) (by decide) checked6_683 <|
    advance (e := 329) (by decide) checked6_728 <|
    advance (e := 0) (by decide) checked6_769 <|
    stop (by decide +kernel)

theorem raw7 : Report kept 13 7 2 2 0 129243 := by
  exact
    advance (e := 128629) (by decide) checked7_0 <|
    advance (e := 128261) (by decide) checked7_1 <|
    advance (e := 127282) (by decide) checked7_2 <|
    advance (e := 126744) (by decide) checked7_3 <|
    advance (e := 126444) (by decide) checked7_4 <|
    advance (e := 125621) (by decide) checked7_5 <|
    advance (e := 125197) (by decide) checked7_6 <|
    advance (e := 124397) (by decide) checked7_7 <|
    advance (e := 123669) (by decide) checked7_9 <|
    advance (e := 123134) (by decide) checked7_10 <|
    advance (e := 122437) (by decide) checked7_12 <|
    advance (e := 121636) (by decide) checked7_13 <|
    advance (e := 120875) (by decide) checked7_15 <|
    advance (e := 120138) (by decide) checked7_17 <|
    advance (e := 119531) (by decide) checked7_20 <|
    advance (e := 118821) (by decide) checked7_22 <|
    advance (e := 118103) (by decide) checked7_26 <|
    advance (e := 117399) (by decide) checked7_28 <|
    advance (e := 116864) (by decide) checked7_31 <|
    advance (e := 116058) (by decide) checked7_33 <|
    advance (e := 115285) (by decide) checked7_37 <|
    advance (e := 114517) (by decide) checked7_43 <|
    advance (e := 113760) (by decide) checked7_51 <|
    advance (e := 112781) (by decide) checked7_58 <|
    advance (e := 112275) (by decide) checked7_59 <|
    advance (e := 111452) (by decide) checked7_61 <|
    advance (e := 111049) (by decide) checked7_62 <|
    advance (e := 110321) (by decide) checked7_65 <|
    advance (e := 110065) (by decide) checked7_67 <|
    advance (e := 109368) (by decide) checked7_68 <|
    advance (e := 109056) (by decide) checked7_70 <|
    advance (e := 108288) (by decide) checked7_72 <|
    advance (e := 107696) (by decide) checked7_76 <|
    advance (e := 107393) (by decide) checked7_80 <|
    advance (e := 106639) (by decide) checked7_83 <|
    advance (e := 106119) (by decide) checked7_87 <|
    advance (e := 105517) (by decide) checked7_91 <|
    advance (e := 104724) (by decide) checked7_99 <|
    advance (e := 104186) (by decide) checked7_115 <|
    advance (e := 103492) (by decide) checked7_116 <|
    advance (e := 103068) (by decide) checked7_118 <|
    advance (e := 102525) (by decide) checked7_119 <|
    advance (e := 101797) (by decide) checked7_121 <|
    advance (e := 101176) (by decide) checked7_122 <|
    advance (e := 100439) (by decide) checked7_125 <|
    advance (e := 99645) (by decide) checked7_128 <|
    advance (e := 98953) (by decide) checked7_130 <|
    advance (e := 98251) (by decide) checked7_133 <|
    advance (e := 97760) (by decide) checked7_140 <|
    advance (e := 97086) (by decide) checked7_143 <|
    advance (e := 96328) (by decide) checked7_147 <|
    advance (e := 95700) (by decide) checked7_155 <|
    advance (e := 94721) (by decide) checked7_170 <|
    advance (e := 94324) (by decide) checked7_171 <|
    advance (e := 93849) (by decide) checked7_173 <|
    advance (e := 93286) (by decide) checked7_174 <|
    advance (e := 92558) (by decide) checked7_176 <|
    advance (e := 92075) (by decide) checked7_178 <|
    advance (e := 91602) (by decide) checked7_181 <|
    advance (e := 90820) (by decide) checked7_183 <|
    advance (e := 90016) (by decide) checked7_187 <|
    advance (e := 89216) (by decide) checked7_195 <|
    advance (e := 88527) (by decide) checked7_200 <|
    advance (e := 88143) (by decide) checked7_212 <|
    advance (e := 87459) (by decide) checked7_227 <|
    advance (e := 86814) (by decide) checked7_229 <|
    advance (e := 86577) (by decide) checked7_231 <|
    advance (e := 85849) (by decide) checked7_232 <|
    advance (e := 85228) (by decide) checked7_233 <|
    advance (e := 84765) (by decide) checked7_236 <|
    advance (e := 83971) (by decide) checked7_239 <|
    advance (e := 83210) (by decide) checked7_241 <|
    advance (e := 82562) (by decide) checked7_246 <|
    advance (e := 81762) (by decide) checked7_254 <|
    advance (e := 80998) (by decide) checked7_259 <|
    advance (e := 80236) (by decide) checked7_270 <|
    advance (e := 79609) (by decide) checked7_284 <|
    advance (e := 78881) (by decide) checked7_287 <|
    advance (e := 78357) (by decide) checked7_289 <|
    advance (e := 77589) (by decide) checked7_294 <|
    advance (e := 77060) (by decide) checked7_298 <|
    advance (e := 76257) (by decide) checked7_309 <|
    advance (e := 75507) (by decide) checked7_319 <|
    advance (e := 74886) (by decide) checked7_343 <|
    advance (e := 74098) (by decide) checked7_346 <|
    advance (e := 73317) (by decide) checked7_353 <|
    advance (e := 72602) (by decide) checked7_365 <|
    advance (e := 71779) (by decide) checked7_389 <|
    advance (e := 71216) (by decide) checked7_390 <|
    advance (e := 70488) (by decide) checked7_392 <|
    advance (e := 69823) (by decide) checked7_393 <|
    advance (e := 69392) (by decide) checked7_397 <|
    advance (e := 69003) (by decide) checked7_400 <|
    advance (e := 68242) (by decide) checked7_402 <|
    advance (e := 67671) (by decide) checked7_406 <|
    advance (e := 67051) (by decide) checked7_415 <|
    advance (e := 66264) (by decide) checked7_419 <|
    advance (e := 65520) (by decide) checked7_435 <|
    advance (e := 64792) (by decide) checked7_448 <|
    advance (e := 64048) (by decide) checked7_449 <|
    advance (e := 63266) (by decide) checked7_452 <|
    advance (e := 62659) (by decide) checked7_458 <|
    advance (e := 61949) (by decide) checked7_460 <|
    advance (e := 61171) (by decide) checked7_464 <|
    advance (e := 60366) (by decide) checked7_474 <|
    advance (e := 59646) (by decide) checked7_487 <|
    advance (e := 58918) (by decide) checked7_503 <|
    advance (e := 58210) (by decide) checked7_505 <|
    advance (e := 57528) (by decide) checked7_510 <|
    advance (e := 56960) (by decide) checked7_515 <|
    advance (e := 56177) (by decide) checked7_528 <|
    advance (e := 55416) (by decide) checked7_558 <|
    advance (e := 54609) (by decide) checked7_562 <|
    advance (e := 53849) (by decide) checked7_571 <|
    advance (e := 53410) (by decide) checked7_586 <|
    advance (e := 52682) (by decide) checked7_608 <|
    advance (e := 51961) (by decide) checked7_609 <|
    advance (e := 51377) (by decide) checked7_614 <|
    advance (e := 50711) (by decide) checked7_621 <|
    advance (e := 49996) (by decide) checked7_636 <|
    advance (e := 49237) (by decide) checked7_666 <|
    advance (e := 48440) (by decide) checked7_676 <|
    advance (e := 47703) (by decide) checked7_692 <|
    advance (e := 46900) (by decide) checked7_718 <|
    advance (e := 46253) (by decide) checked7_743 <|
    advance (e := 45556) (by decide) checked7_799 <|
    advance (e := 45083) (by decide) checked7_800 <|
    advance (e := 44503) (by decide) checked7_802 <|
    advance (e := 44114) (by decide) checked7_803 <|
    advance (e := 43353) (by decide) checked7_805 <|
    advance (e := 42616) (by decide) checked7_809 <|
    advance (e := 41841) (by decide) checked7_814 <|
    advance (e := 41066) (by decide) checked7_827 <|
    advance (e := 40437) (by decide) checked7_841 <|
    advance (e := 39643) (by decide) checked7_858 <|
    advance (e := 38902) (by decide) checked7_860 <|
    advance (e := 38129) (by decide) checked7_863 <|
    advance (e := 37361) (by decide) checked7_868 <|
    advance (e := 36644) (by decide) checked7_876 <|
    advance (e := 36082) (by decide) checked7_887 <|
    advance (e := 35770) (by decide) checked7_912 <|
    advance (e := 35002) (by decide) checked7_913 <|
    advance (e := 34410) (by decide) checked7_916 <|
    advance (e := 33600) (by decide) checked7_920 <|
    advance (e := 32931) (by decide) checked7_935 <|
    advance (e := 32153) (by decide) checked7_969 <|
    advance (e := 31389) (by decide) checked7_975 <|
    advance (e := 30964) (by decide) checked7_993 <|
    advance (e := 30182) (by decide) checked7_1018 <|
    advance (e := 29378) (by decide) checked7_1021 <|
    advance (e := 28578) (by decide) checked7_1028 <|
    advance (e := 28007) (by decide) checked7_1060 <|
    advance (e := 27239) (by decide) checked7_1079 <|
    advance (e := 26575) (by decide) checked7_1100 <|
    advance (e := 25800) (by decide) checked7_1128 <|
    advance (e := 25051) (by decide) checked7_1178 <|
    advance (e := 24257) (by decide) checked7_1210 <|
    advance (e := 23450) (by decide) checked7_1217 <|
    advance (e := 22640) (by decide) checked7_1266 <|
    advance (e := 21846) (by decide) checked7_1283 <|
    advance (e := 21093) (by decide) checked7_1326 <|
    advance (e := 20498) (by decide) checked7_1401 <|
    advance (e := 19888) (by decide) checked7_1489 <|
    advance (e := 19120) (by decide) checked7_1536 <|
    advance (e := 18500) (by decide) checked7_1539 <|
    advance (e := 17877) (by decide) checked7_1543 <|
    advance (e := 17102) (by decide) checked7_1548 <|
    advance (e := 16450) (by decide) checked7_1561 <|
    advance (e := 15702) (by decide) checked7_1592 <|
    advance (e := 15065) (by decide) checked7_1595 <|
    advance (e := 14292) (by decide) checked7_1599 <|
    advance (e := 13574) (by decide) checked7_1605 <|
    advance (e := 12809) (by decide) checked7_1619 <|
    advance (e := 12289) (by decide) checked7_1649 <|
    advance (e := 11687) (by decide) checked7_1652 <|
    advance (e := 10893) (by decide) checked7_1659 <|
    advance (e := 10133) (by decide) checked7_1704 <|
    advance (e := 9573) (by decide) checked7_1715 <|
    advance (e := 8930) (by decide) checked7_1754 <|
    advance (e := 8159) (by decide) checked7_1758 <|
    advance (e := 7366) (by decide) checked7_1773 <|
    advance (e := 6640) (by decide) checked7_1817 <|
    advance (e := 5972) (by decide) checked7_1864 <|
    advance (e := 5172) (by decide) checked7_1945 <|
    advance (e := 4490) (by decide) checked7_1951 <|
    advance (e := 3772) (by decide) checked7_2003 <|
    advance (e := 2972) (by decide) checked7_2052 <|
    advance (e := 2633) (by decide) checked7_2139 <|
    advance (e := 1831) (by decide) checked7_2227 <|
    advance (e := 1091) (by decide) checked7_2282 <|
    advance (e := 652) (by decide) checked7_2370 <|
    advance (e := 320) (by decide) checked7_2458 <|
    advance (e := 89) (by decide) checked7_2546 <|
    advance (e := 16) (by decide) checked7_2634 <|
    advance (e := 0) (by decide) checked7_2722 <|
    stop (by decide +kernel)

theorem raw8 : Report kept 13 8 2 2 0 24667 := by
  exact
    advance (e := 24061) (by decide) checked8_0 <|
    advance (e := 23098) (by decide) checked8_2 <|
    advance (e := 22887) (by decide) checked8_3 <|
    advance (e := 22081) (by decide) checked8_5 <|
    advance (e := 21374) (by decide) checked8_7 <|
    advance (e := 20764) (by decide) checked8_11 <|
    advance (e := 19954) (by decide) checked8_13 <|
    advance (e := 19172) (by decide) checked8_19 <|
    advance (e := 18405) (by decide) checked8_25 <|
    advance (e := 17927) (by decide) checked8_38 <|
    advance (e := 17521) (by decide) checked8_56 <|
    advance (e := 16558) (by decide) checked8_57 <|
    advance (e := 16487) (by decide) checked8_58 <|
    advance (e := 15686) (by decide) checked8_60 <|
    advance (e := 14878) (by decide) checked8_64 <|
    advance (e := 14068) (by decide) checked8_73 <|
    advance (e := 13302) (by decide) checked8_93 <|
    advance (e := 13107) (by decide) checked8_124 <|
    advance (e := 12144) (by decide) checked8_133 <|
    advance (e := 11362) (by decide) checked8_134 <|
    advance (e := 10705) (by decide) checked8_139 <|
    advance (e := 9969) (by decide) checked8_153 <|
    advance (e := 9226) (by decide) checked8_193 <|
    advance (e := 9065) (by decide) checked8_216 <|
    advance (e := 8321) (by decide) checked8_231 <|
    advance (e := 7530) (by decide) checked8_232 <|
    advance (e := 6723) (by decide) checked8_239 <|
    advance (e := 5914) (by decide) checked8_270 <|
    advance (e := 5605) (by decide) checked8_318 <|
    advance (e := 5039) (by decide) checked8_350 <|
    advance (e := 4260) (by decide) checked8_351 <|
    advance (e := 3459) (by decide) checked8_358 <|
    advance (e := 2896) (by decide) checked8_422 <|
    advance (e := 2202) (by decide) checked8_490 <|
    advance (e := 1416) (by decide) checked8_494 <|
    advance (e := 633) (by decide) checked8_567 <|
    advance (e := 134) (by decide) checked8_655 <|
    advance (e := 0) (by decide) checked8_743 <|
    advance (e := 0) (by decide) checked8_831 <|
    stop (by decide +kernel)

theorem found (n : ℕ) (a : 1 ≤ n) (b : n ≤ 8) : AllFound kept 13 n 2 := by
  rcases (show n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (report (by decide) (by decide) raw1).1
  · exact (report (by decide) (by decide) raw2).1
  · exact (report (by decide) (by decide) raw3).1
  · exact (report (by decide) (by decide) raw4).1
  · exact (report (by decide) (by decide) raw5).1
  · exact (report (by decide) (by decide) raw6).1
  · exact (report (by decide) (by decide) raw7).1
  · exact (report (by decide) (by decide) raw8).1

theorem checked_heights :
    (([5,6,7,8] : List ℕ).map fun n => (total 13 n 2 2 0).length) =
      [76,22396,129243,24667] := by
  simp only [List.map_cons,List.map_nil,raw5.2,raw6.2,raw7.2,raw8.2]

end Xu.Tiling.Thirteen
