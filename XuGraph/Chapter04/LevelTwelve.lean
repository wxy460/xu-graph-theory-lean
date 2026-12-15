import XuGraph.Chapter04.TwelveSmall
import XuGraph.Chapter04.TwelveSeven
import XuGraph.Chapter04.TwelveEight

namespace Xu.Tiling
open LevelSearch
namespace Twelve

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 30000000

theorem found (n : ℕ) (a : 1 ≤ n) (b : n ≤ 7) : AllFound kept 12 n 2 := by
  rcases (show n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact found1
  · exact found2
  · exact found3
  · exact found4
  · exact found5
  · exact found6
  · exact found7

def entryCounts : List ℕ := [
  [
    heights5_0.length].sum,
  [
    heights6_0.length,heights6_9.length,heights6_17.length,heights6_27.length,heights6_39.length,
    heights6_53.length,heights6_59.length,heights6_66.length,heights6_75.length,heights6_88.length,
    heights6_104.length,heights6_110.length,heights6_118.length,heights6_131.length,heights6_141.length,
    heights6_158.length,heights6_165.length,heights6_178.length,heights6_195.length,heights6_211.length,
    heights6_220.length,heights6_235.length,heights6_247.length,heights6_263.length,heights6_274.length,
    heights6_290.length,heights6_313.length,heights6_325.length,heights6_349.length,heights6_378.length,
    heights6_404.length,heights6_421.length,heights6_437.length,heights6_454.length,heights6_475.length,
    heights6_499.length,heights6_524.length,heights6_549.length,heights6_596.length,heights6_624.length,
    heights6_656.length,heights6_728.length].sum,
  [
    heights7_0.length,heights7_2.length,heights7_3.length,heights7_5.length,heights7_6.length,
    heights7_9.length,heights7_12.length,heights7_14.length,heights7_18.length,heights7_26.length,
    heights7_32.length,heights7_50.length,heights7_51.length,heights7_53.length,heights7_54.length,
    heights7_56.length,heights7_61.length,heights7_65.length,heights7_77.length,heights7_102.length,
    heights7_107.length,heights7_113.length,heights7_127.length,heights7_135.length,heights7_136.length,
    heights7_139.length,heights7_143.length,heights7_154.length,heights7_185.length,heights7_190.length,
    heights7_198.length,heights7_221.length,heights7_234.length,heights7_270.length,heights7_271.length,
    heights7_274.length,heights7_285.length,heights7_322.length,heights7_333.length,heights7_356.length,
    heights7_391.length,heights7_417.length,heights7_470.length,heights7_471.length,heights7_474.length,
    heights7_495.length,heights7_525.length,heights7_556.length,heights7_605.length,heights7_671.length,
    heights7_751.length,heights7_763.length,heights7_835.length,heights7_950.length].sum]

theorem checked_heights : entryCounts = [242, 12364, 14059] := by decide +kernel

end Twelve

end Xu.Tiling
