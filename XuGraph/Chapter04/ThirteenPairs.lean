import XuGraph.Chapter04.ThirteenPairProof

namespace Xu.Tiling.Thirteen
open LevelSearch Template Frame

set_option Elab.async false
set_option maxHeartbeats 90000000
set_option maxRecDepth 16000

theorem packet0 :
    packet set0 [57,184] ∧ set0.length = 24 ∧
      joinCount set0 set0 = 16 ∧ usedCount set0 set0 = 8 := by
  decide +kernel

theorem packet1 :
    packet set1 [75,104,105,192] ∧ set1.length = 30 ∧
      joinCount set1 set1 = 32 ∧ usedCount set1 set1 = 16 := by
  decide +kernel

theorem packet2 :
    packet set2 [50] ∧ set2.length = 22 ∧
      joinCount set2 set2 = 8 ∧ usedCount set2 set2 = 4 := by
  decide +kernel

theorem packet3 :
    packet set3 [130] ∧ set3.length = 12 ∧
      joinCount set3 set3 = 8 ∧ usedCount set3 set3 = 4 := by
  decide +kernel

theorem packet4 :
    packet set4 [12,35,52,86] ∧ set4.length = 34 ∧
      joinCount set4 set4 = 32 ∧ usedCount set4 set4 = 16 := by
  decide +kernel

theorem packet5 :
    packet set5 [46,185,186,213,214,215,216] ∧ set5.length = 28 ∧
      joinCount set5 set5 = 56 ∧ usedCount set5 set5 = 20 := by
  decide +kernel

theorem packet6 :
    packet set6 [] ∧ set6.length = 6 ∧
      joinCount set6 set6 = 0 ∧ usedCount set6 set6 = 0 := by
  decide +kernel

theorem packet7 :
    packet set7 [] ∧ set7.length = 6 ∧
      joinCount set7 set7 = 0 ∧ usedCount set7 set7 = 0 := by
  decide +kernel

theorem joined0 : Census [set0,set1,set2,set3,set4,set5,set6,set7] 162 152 68 :=
  thenCons (u := 138) (v := 136) (w := 60) packet0 <|
  thenCons (u := 108) (v := 104) (w := 44) packet1 <|
  thenCons (u := 86) (v := 96) (w := 40) packet2 <|
  thenCons (u := 74) (v := 88) (w := 36) packet3 <|
  thenCons (u := 40) (v := 56) (w := 20) packet4 <|
  thenCons (u := 12) (v := 0) (w := 0) packet5 <|
  thenCons (u := 6) (v := 0) (w := 0) packet6 <|
  thenCons (u := 0) (v := 0) (w := 0) packet7 <|
  none_left

theorem packet8 :
    packet set8 [61,79,101] ∧ set8.length = 18 ∧
      joinCount set8 set8 = 24 ∧ usedCount set8 set8 = 12 := by
  decide +kernel

theorem packet9 :
    packet set9 [19,20,87,157,190] ∧ set9.length = 28 ∧
      joinCount set9 set9 = 40 ∧ usedCount set9 set9 = 20 := by
  decide +kernel

theorem packet10 :
    packet set10 [41,43,90,140,162] ∧ set10.length = 42 ∧
      joinCount set10 set10 = 40 ∧ usedCount set10 set10 = 20 := by
  decide +kernel

theorem packet11 :
    packet set11 [0,13,53,71] ∧ set11.length = 38 ∧
      joinCount set11 set11 = 32 ∧ usedCount set11 set11 = 16 := by
  decide +kernel

theorem packet12 :
    packet set12 [122,159,161,196] ∧ set12.length = 26 ∧
      joinCount set12 set12 = 32 ∧ usedCount set12 set12 = 16 := by
  decide +kernel

theorem packet13 :
    packet set13 [28,138,141,142,210] ∧ set13.length = 32 ∧
      joinCount set13 set13 = 40 ∧ usedCount set13 set13 = 20 := by
  decide +kernel

theorem packet14 :
    packet set14 [] ∧ set14.length = 12 ∧
      joinCount set14 set14 = 0 ∧ usedCount set14 set14 = 0 := by
  decide +kernel

theorem packet15 :
    packet set15 [] ∧ set15.length = 14 ∧
      joinCount set15 set15 = 0 ∧ usedCount set15 set15 = 0 := by
  decide +kernel

theorem joined8 : Census [set8,set9,set10,set11,set12,set13,set14,set15] 210 208 104 :=
  thenCons (u := 192) (v := 184) (w := 92) packet8 <|
  thenCons (u := 164) (v := 144) (w := 72) packet9 <|
  thenCons (u := 122) (v := 104) (w := 52) packet10 <|
  thenCons (u := 84) (v := 72) (w := 36) packet11 <|
  thenCons (u := 58) (v := 40) (w := 20) packet12 <|
  thenCons (u := 26) (v := 0) (w := 0) packet13 <|
  thenCons (u := 14) (v := 0) (w := 0) packet14 <|
  thenCons (u := 0) (v := 0) (w := 0) packet15 <|
  none_left

theorem packet16 :
    packet set16 [44] ∧ set16.length = 24 ∧
      joinCount set16 set16 = 8 ∧ usedCount set16 set16 = 4 := by
  decide +kernel

theorem packet17 :
    packet set17 [62] ∧ set17.length = 16 ∧
      joinCount set17 set17 = 8 ∧ usedCount set17 set17 = 4 := by
  decide +kernel

theorem packet18 :
    packet set18 [74,118] ∧ set18.length = 36 ∧
      joinCount set18 set18 = 16 ∧ usedCount set18 set18 = 8 := by
  decide +kernel

theorem packet19 :
    packet set19 [156,188] ∧ set19.length = 22 ∧
      joinCount set19 set19 = 16 ∧ usedCount set19 set19 = 8 := by
  decide +kernel

theorem packet20 :
    packet set20 [93,180,181] ∧ set20.length = 16 ∧
      joinCount set20 set20 = 24 ∧ usedCount set20 set20 = 12 := by
  decide +kernel

theorem packet21 :
    packet set21 [136,189] ∧ set21.length = 18 ∧
      joinCount set21 set21 = 16 ∧ usedCount set21 set21 = 8 := by
  decide +kernel

theorem packet22 :
    packet set22 [70] ∧ set22.length = 12 ∧
      joinCount set22 set22 = 8 ∧ usedCount set22 set22 = 4 := by
  decide +kernel

theorem packet23 :
    packet set23 [] ∧ set23.length = 14 ∧
      joinCount set23 set23 = 0 ∧ usedCount set23 set23 = 0 := by
  decide +kernel

theorem joined16 : Census [set16,set17,set18,set19,set20,set21,set22,set23] 158 96 48 :=
  thenCons (u := 134) (v := 88) (w := 44) packet16 <|
  thenCons (u := 118) (v := 80) (w := 40) packet17 <|
  thenCons (u := 82) (v := 64) (w := 32) packet18 <|
  thenCons (u := 60) (v := 48) (w := 24) packet19 <|
  thenCons (u := 44) (v := 24) (w := 12) packet20 <|
  thenCons (u := 26) (v := 8) (w := 4) packet21 <|
  thenCons (u := 14) (v := 0) (w := 0) packet22 <|
  thenCons (u := 0) (v := 0) (w := 0) packet23 <|
  none_left

theorem packet24 :
    packet set24 [65,89] ∧ set24.length = 26 ∧
      joinCount set24 set24 = 16 ∧ usedCount set24 set24 = 8 := by
  decide +kernel

theorem packet25 :
    packet set25 [32,33,207] ∧ set25.length = 20 ∧
      joinCount set25 set25 = 24 ∧ usedCount set25 set25 = 12 := by
  decide +kernel

theorem packet26 :
    packet set26 [84] ∧ set26.length = 14 ∧
      joinCount set26 set26 = 8 ∧ usedCount set26 set26 = 4 := by
  decide +kernel

theorem packet27 :
    packet set27 [] ∧ set27.length = 16 ∧
      joinCount set27 set27 = 0 ∧ usedCount set27 set27 = 0 := by
  decide +kernel

theorem packet28 :
    packet set28 [31,134] ∧ set28.length = 26 ∧
      joinCount set28 set28 = 16 ∧ usedCount set28 set28 = 8 := by
  decide +kernel

theorem packet29 :
    packet set29 [144] ∧ set29.length = 18 ∧
      joinCount set29 set29 = 8 ∧ usedCount set29 set29 = 4 := by
  decide +kernel

theorem packet30 :
    packet set30 [204] ∧ set30.length = 18 ∧
      joinCount set30 set30 = 8 ∧ usedCount set30 set30 = 4 := by
  decide +kernel

theorem packet31 :
    packet set31 [126] ∧ set31.length = 16 ∧
      joinCount set31 set31 = 8 ∧ usedCount set31 set31 = 4 := by
  decide +kernel

theorem joined24 : Census [set24,set25,set26,set27,set28,set29,set30,set31] 154 88 44 :=
  thenCons (u := 128) (v := 72) (w := 36) packet24 <|
  thenCons (u := 108) (v := 48) (w := 24) packet25 <|
  thenCons (u := 94) (v := 40) (w := 20) packet26 <|
  thenCons (u := 78) (v := 40) (w := 20) packet27 <|
  thenCons (u := 52) (v := 24) (w := 12) packet28 <|
  thenCons (u := 34) (v := 16) (w := 8) packet29 <|
  thenCons (u := 16) (v := 8) (w := 4) packet30 <|
  thenCons (u := 0) (v := 0) (w := 0) packet31 <|
  none_left

theorem packet32 :
    packet set32 [] ∧ set32.length = 18 ∧
      joinCount set32 set32 = 0 ∧ usedCount set32 set32 = 0 := by
  decide +kernel

theorem packet33 :
    packet set33 [135] ∧ set33.length = 14 ∧
      joinCount set33 set33 = 8 ∧ usedCount set33 set33 = 4 := by
  decide +kernel

theorem packet34 :
    packet set34 [16,113] ∧ set34.length = 16 ∧
      joinCount set34 set34 = 16 ∧ usedCount set34 set34 = 8 := by
  decide +kernel

theorem packet35 :
    packet set35 [29,45] ∧ set35.length = 26 ∧
      joinCount set35 set35 = 16 ∧ usedCount set35 set35 = 8 := by
  decide +kernel

theorem packet36 :
    packet set36 [81,206] ∧ set36.length = 14 ∧
      joinCount set36 set36 = 16 ∧ usedCount set36 set36 = 8 := by
  decide +kernel

theorem packet37 :
    packet set37 [14] ∧ set37.length = 12 ∧
      joinCount set37 set37 = 8 ∧ usedCount set37 set37 = 4 := by
  decide +kernel

theorem packet38 :
    packet set38 [94] ∧ set38.length = 20 ∧
      joinCount set38 set38 = 8 ∧ usedCount set38 set38 = 4 := by
  decide +kernel

theorem packet39 :
    packet set39 [60,139,143,174] ∧ set39.length = 26 ∧
      joinCount set39 set39 = 32 ∧ usedCount set39 set39 = 16 := by
  decide +kernel

theorem joined32 : Census [set32,set33,set34,set35,set36,set37,set38,set39] 146 104 52 :=
  thenCons (u := 128) (v := 104) (w := 52) packet32 <|
  thenCons (u := 114) (v := 96) (w := 48) packet33 <|
  thenCons (u := 98) (v := 80) (w := 40) packet34 <|
  thenCons (u := 72) (v := 64) (w := 32) packet35 <|
  thenCons (u := 58) (v := 48) (w := 24) packet36 <|
  thenCons (u := 46) (v := 40) (w := 20) packet37 <|
  thenCons (u := 26) (v := 32) (w := 16) packet38 <|
  thenCons (u := 0) (v := 0) (w := 0) packet39 <|
  none_left

theorem packet40 :
    packet set40 [55,108] ∧ set40.length = 28 ∧
      joinCount set40 set40 = 16 ∧ usedCount set40 set40 = 8 := by
  decide +kernel

theorem packet41 :
    packet set41 [168] ∧ set41.length = 8 ∧
      joinCount set41 set41 = 8 ∧ usedCount set41 set41 = 4 := by
  decide +kernel

theorem packet42 :
    packet set42 [205] ∧ set42.length = 16 ∧
      joinCount set42 set42 = 8 ∧ usedCount set42 set42 = 4 := by
  decide +kernel

theorem packet43 :
    packet set43 [131] ∧ set43.length = 26 ∧
      joinCount set43 set43 = 8 ∧ usedCount set43 set43 = 4 := by
  decide +kernel

theorem packet44 :
    packet set44 [3,102] ∧ set44.length = 14 ∧
      joinCount set44 set44 = 16 ∧ usedCount set44 set44 = 8 := by
  decide +kernel

theorem packet45 :
    packet set45 [58,64,147,176] ∧ set45.length = 22 ∧
      joinCount set45 set45 = 32 ∧ usedCount set45 set45 = 16 := by
  decide +kernel

theorem packet46 :
    packet set46 [59,179] ∧ set46.length = 20 ∧
      joinCount set46 set46 = 16 ∧ usedCount set46 set46 = 8 := by
  decide +kernel

theorem packet47 :
    packet set47 [208] ∧ set47.length = 10 ∧
      joinCount set47 set47 = 8 ∧ usedCount set47 set47 = 4 := by
  decide +kernel

theorem joined40 : Census [set40,set41,set42,set43,set44,set45,set46,set47] 144 112 56 :=
  thenCons (u := 116) (v := 96) (w := 48) packet40 <|
  thenCons (u := 108) (v := 88) (w := 44) packet41 <|
  thenCons (u := 92) (v := 80) (w := 40) packet42 <|
  thenCons (u := 66) (v := 72) (w := 36) packet43 <|
  thenCons (u := 52) (v := 56) (w := 28) packet44 <|
  thenCons (u := 30) (v := 24) (w := 12) packet45 <|
  thenCons (u := 10) (v := 8) (w := 4) packet46 <|
  thenCons (u := 0) (v := 0) (w := 0) packet47 <|
  none_left

theorem packet48 :
    packet set48 [129] ∧ set48.length = 14 ∧
      joinCount set48 set48 = 8 ∧ usedCount set48 set48 = 4 := by
  decide +kernel

theorem packet49 :
    packet set49 [] ∧ set49.length = 18 ∧
      joinCount set49 set49 = 0 ∧ usedCount set49 set49 = 0 := by
  decide +kernel

theorem packet50 :
    packet set50 [7] ∧ set50.length = 12 ∧
      joinCount set50 set50 = 8 ∧ usedCount set50 set50 = 4 := by
  decide +kernel

theorem packet51 :
    packet set51 [114,154] ∧ set51.length = 10 ∧
      joinCount set51 set51 = 16 ∧ usedCount set51 set51 = 8 := by
  decide +kernel

theorem packet52 :
    packet set52 [123] ∧ set52.length = 18 ∧
      joinCount set52 set52 = 8 ∧ usedCount set52 set52 = 4 := by
  decide +kernel

theorem packet53 :
    packet set53 [] ∧ set53.length = 8 ∧
      joinCount set53 set53 = 0 ∧ usedCount set53 set53 = 0 := by
  decide +kernel

theorem packet54 :
    packet set54 [48,202] ∧ set54.length = 26 ∧
      joinCount set54 set54 = 16 ∧ usedCount set54 set54 = 8 := by
  decide +kernel

theorem packet55 :
    packet set55 [68] ∧ set55.length = 10 ∧
      joinCount set55 set55 = 8 ∧ usedCount set55 set55 = 4 := by
  decide +kernel

theorem joined48 : Census [set48,set49,set50,set51,set52,set53,set54,set55] 116 64 32 :=
  thenCons (u := 102) (v := 56) (w := 28) packet48 <|
  thenCons (u := 84) (v := 56) (w := 28) packet49 <|
  thenCons (u := 72) (v := 48) (w := 24) packet50 <|
  thenCons (u := 62) (v := 32) (w := 16) packet51 <|
  thenCons (u := 44) (v := 24) (w := 12) packet52 <|
  thenCons (u := 36) (v := 24) (w := 12) packet53 <|
  thenCons (u := 10) (v := 8) (w := 4) packet54 <|
  thenCons (u := 0) (v := 0) (w := 0) packet55 <|
  none_left

theorem packet56 :
    packet set56 [97] ∧ set56.length = 20 ∧
      joinCount set56 set56 = 8 ∧ usedCount set56 set56 = 4 := by
  decide +kernel

theorem packet57 :
    packet set57 [] ∧ set57.length = 10 ∧
      joinCount set57 set57 = 0 ∧ usedCount set57 set57 = 0 := by
  decide +kernel

theorem packet58 :
    packet set58 [9,193] ∧ set58.length = 18 ∧
      joinCount set58 set58 = 16 ∧ usedCount set58 set58 = 8 := by
  decide +kernel

theorem packet59 :
    packet set59 [8] ∧ set59.length = 26 ∧
      joinCount set59 set59 = 8 ∧ usedCount set59 set59 = 4 := by
  decide +kernel

theorem packet60 :
    packet set60 [24,25] ∧ set60.length = 20 ∧
      joinCount set60 set60 = 16 ∧ usedCount set60 set60 = 8 := by
  decide +kernel

theorem packet61 :
    packet set61 [] ∧ set61.length = 4 ∧
      joinCount set61 set61 = 0 ∧ usedCount set61 set61 = 0 := by
  decide +kernel

theorem packet62 :
    packet set62 [103,173,183] ∧ set62.length = 26 ∧
      joinCount set62 set62 = 24 ∧ usedCount set62 set62 = 12 := by
  decide +kernel

theorem packet63 :
    packet set63 [98] ∧ set63.length = 12 ∧
      joinCount set63 set63 = 8 ∧ usedCount set63 set63 = 4 := by
  decide +kernel

theorem joined56 : Census [set56,set57,set58,set59,set60,set61,set62,set63] 136 80 40 :=
  thenCons (u := 116) (v := 72) (w := 36) packet56 <|
  thenCons (u := 106) (v := 72) (w := 36) packet57 <|
  thenCons (u := 88) (v := 56) (w := 28) packet58 <|
  thenCons (u := 62) (v := 48) (w := 24) packet59 <|
  thenCons (u := 42) (v := 32) (w := 16) packet60 <|
  thenCons (u := 38) (v := 32) (w := 16) packet61 <|
  thenCons (u := 12) (v := 8) (w := 4) packet62 <|
  thenCons (u := 0) (v := 0) (w := 0) packet63 <|
  none_left

theorem packet64 :
    packet set64 [203] ∧ set64.length = 10 ∧
      joinCount set64 set64 = 8 ∧ usedCount set64 set64 = 4 := by
  decide +kernel

theorem packet65 :
    packet set65 [56,66,209] ∧ set65.length = 28 ∧
      joinCount set65 set65 = 24 ∧ usedCount set65 set65 = 12 := by
  decide +kernel

theorem packet66 :
    packet set66 [2] ∧ set66.length = 10 ∧
      joinCount set66 set66 = 8 ∧ usedCount set66 set66 = 4 := by
  decide +kernel

theorem packet67 :
    packet set67 [83,145,146] ∧ set67.length = 16 ∧
      joinCount set67 set67 = 24 ∧ usedCount set67 set67 = 12 := by
  decide +kernel

theorem packet68 :
    packet set68 [] ∧ set68.length = 10 ∧
      joinCount set68 set68 = 0 ∧ usedCount set68 set68 = 0 := by
  decide +kernel

theorem packet69 :
    packet set69 [116,170] ∧ set69.length = 22 ∧
      joinCount set69 set69 = 16 ∧ usedCount set69 set69 = 8 := by
  decide +kernel

theorem packet70 :
    packet set70 [150,171] ∧ set70.length = 18 ∧
      joinCount set70 set70 = 16 ∧ usedCount set70 set70 = 8 := by
  decide +kernel

theorem packet71 :
    packet set71 [] ∧ set71.length = 12 ∧
      joinCount set71 set71 = 0 ∧ usedCount set71 set71 = 0 := by
  decide +kernel

theorem joined64 : Census [set64,set65,set66,set67,set68,set69,set70,set71] 126 96 48 :=
  thenCons (u := 116) (v := 88) (w := 44) packet64 <|
  thenCons (u := 88) (v := 64) (w := 32) packet65 <|
  thenCons (u := 78) (v := 56) (w := 28) packet66 <|
  thenCons (u := 62) (v := 32) (w := 16) packet67 <|
  thenCons (u := 52) (v := 32) (w := 16) packet68 <|
  thenCons (u := 30) (v := 16) (w := 8) packet69 <|
  thenCons (u := 12) (v := 0) (w := 0) packet70 <|
  thenCons (u := 0) (v := 0) (w := 0) packet71 <|
  none_left

theorem packet72 :
    packet set72 [39] ∧ set72.length = 16 ∧
      joinCount set72 set72 = 8 ∧ usedCount set72 set72 = 4 := by
  decide +kernel

theorem packet73 :
    packet set73 [47] ∧ set73.length = 18 ∧
      joinCount set73 set73 = 8 ∧ usedCount set73 set73 = 4 := by
  decide +kernel

theorem packet74 :
    packet set74 [15,212] ∧ set74.length = 24 ∧
      joinCount set74 set74 = 16 ∧ usedCount set74 set74 = 8 := by
  decide +kernel

theorem packet75 :
    packet set75 [125] ∧ set75.length = 10 ∧
      joinCount set75 set75 = 8 ∧ usedCount set75 set75 = 4 := by
  decide +kernel

theorem packet76 :
    packet set76 [49] ∧ set76.length = 20 ∧
      joinCount set76 set76 = 8 ∧ usedCount set76 set76 = 4 := by
  decide +kernel

theorem packet77 :
    packet set77 [69] ∧ set77.length = 18 ∧
      joinCount set77 set77 = 8 ∧ usedCount set77 set77 = 4 := by
  decide +kernel

theorem packet78 :
    packet set78 [6] ∧ set78.length = 6 ∧
      joinCount set78 set78 = 8 ∧ usedCount set78 set78 = 4 := by
  decide +kernel

theorem packet79 :
    packet set79 [80] ∧ set79.length = 12 ∧
      joinCount set79 set79 = 8 ∧ usedCount set79 set79 = 4 := by
  decide +kernel

theorem joined72 : Census [set72,set73,set74,set75,set76,set77,set78,set79] 124 72 36 :=
  thenCons (u := 108) (v := 64) (w := 32) packet72 <|
  thenCons (u := 90) (v := 56) (w := 28) packet73 <|
  thenCons (u := 66) (v := 40) (w := 20) packet74 <|
  thenCons (u := 56) (v := 32) (w := 16) packet75 <|
  thenCons (u := 36) (v := 24) (w := 12) packet76 <|
  thenCons (u := 18) (v := 16) (w := 8) packet77 <|
  thenCons (u := 12) (v := 8) (w := 4) packet78 <|
  thenCons (u := 0) (v := 0) (w := 0) packet79 <|
  none_left

theorem packet80 :
    packet set80 [10,100,165,166,200] ∧ set80.length = 34 ∧
      joinCount set80 set80 = 40 ∧ usedCount set80 set80 = 20 := by
  decide +kernel

theorem packet81 :
    packet set81 [] ∧ set81.length = 10 ∧
      joinCount set81 set81 = 0 ∧ usedCount set81 set81 = 0 := by
  decide +kernel

theorem packet82 :
    packet set82 [34,54] ∧ set82.length = 18 ∧
      joinCount set82 set82 = 16 ∧ usedCount set82 set82 = 8 := by
  decide +kernel

theorem packet83 :
    packet set83 [175,197] ∧ set83.length = 18 ∧
      joinCount set83 set83 = 16 ∧ usedCount set83 set83 = 8 := by
  decide +kernel

theorem packet84 :
    packet set84 [] ∧ set84.length = 20 ∧
      joinCount set84 set84 = 0 ∧ usedCount set84 set84 = 0 := by
  decide +kernel

theorem packet85 :
    packet set85 [] ∧ set85.length = 8 ∧
      joinCount set85 set85 = 0 ∧ usedCount set85 set85 = 0 := by
  decide +kernel

theorem packet86 :
    packet set86 [88,178] ∧ set86.length = 10 ∧
      joinCount set86 set86 = 16 ∧ usedCount set86 set86 = 8 := by
  decide +kernel

theorem packet87 :
    packet set87 [51] ∧ set87.length = 20 ∧
      joinCount set87 set87 = 8 ∧ usedCount set87 set87 = 4 := by
  decide +kernel

theorem joined80 : Census [set80,set81,set82,set83,set84,set85,set86,set87] 138 96 48 :=
  thenCons (u := 104) (v := 56) (w := 28) packet80 <|
  thenCons (u := 94) (v := 56) (w := 28) packet81 <|
  thenCons (u := 76) (v := 40) (w := 20) packet82 <|
  thenCons (u := 58) (v := 24) (w := 12) packet83 <|
  thenCons (u := 38) (v := 24) (w := 12) packet84 <|
  thenCons (u := 30) (v := 24) (w := 12) packet85 <|
  thenCons (u := 20) (v := 8) (w := 4) packet86 <|
  thenCons (u := 0) (v := 0) (w := 0) packet87 <|
  none_left

theorem packet88 :
    packet set88 [182] ∧ set88.length = 10 ∧
      joinCount set88 set88 = 8 ∧ usedCount set88 set88 = 4 := by
  decide +kernel

theorem packet89 :
    packet set89 [] ∧ set89.length = 12 ∧
      joinCount set89 set89 = 0 ∧ usedCount set89 set89 = 0 := by
  decide +kernel

theorem packet90 :
    packet set90 [11,30,76] ∧ set90.length = 18 ∧
      joinCount set90 set90 = 24 ∧ usedCount set90 set90 = 12 := by
  decide +kernel

theorem packet91 :
    packet set91 [133] ∧ set91.length = 4 ∧
      joinCount set91 set91 = 8 ∧ usedCount set91 set91 = 4 := by
  decide +kernel

theorem packet92 :
    packet set92 [111,112,177] ∧ set92.length = 24 ∧
      joinCount set92 set92 = 24 ∧ usedCount set92 set92 = 12 := by
  decide +kernel

theorem packet93 :
    packet set93 [27,72,82,149,155,160,164] ∧ set93.length = 42 ∧
      joinCount set93 set93 = 56 ∧ usedCount set93 set93 = 28 := by
  decide +kernel

theorem packet94 :
    packet set94 [17,78] ∧ set94.length = 20 ∧
      joinCount set94 set94 = 16 ∧ usedCount set94 set94 = 8 := by
  decide +kernel

theorem packet95 :
    packet set95 [201] ∧ set95.length = 22 ∧
      joinCount set95 set95 = 8 ∧ usedCount set95 set95 = 4 := by
  decide +kernel

theorem joined88 : Census [set88,set89,set90,set91,set92,set93,set94,set95] 152 144 72 :=
  thenCons (u := 142) (v := 136) (w := 68) packet88 <|
  thenCons (u := 130) (v := 136) (w := 68) packet89 <|
  thenCons (u := 112) (v := 112) (w := 56) packet90 <|
  thenCons (u := 108) (v := 104) (w := 52) packet91 <|
  thenCons (u := 84) (v := 80) (w := 40) packet92 <|
  thenCons (u := 42) (v := 24) (w := 12) packet93 <|
  thenCons (u := 22) (v := 8) (w := 4) packet94 <|
  thenCons (u := 0) (v := 0) (w := 0) packet95 <|
  none_left

theorem packet96 :
    packet set96 [195] ∧ set96.length = 22 ∧
      joinCount set96 set96 = 8 ∧ usedCount set96 set96 = 4 := by
  decide +kernel

theorem packet97 :
    packet set97 [1,128] ∧ set97.length = 10 ∧
      joinCount set97 set97 = 16 ∧ usedCount set97 set97 = 8 := by
  decide +kernel

theorem packet98 :
    packet set98 [42,132] ∧ set98.length = 14 ∧
      joinCount set98 set98 = 16 ∧ usedCount set98 set98 = 8 := by
  decide +kernel

theorem packet99 :
    packet set99 [121,194] ∧ set99.length = 20 ∧
      joinCount set99 set99 = 16 ∧ usedCount set99 set99 = 8 := by
  decide +kernel

theorem packet100 :
    packet set100 [158] ∧ set100.length = 12 ∧
      joinCount set100 set100 = 8 ∧ usedCount set100 set100 = 4 := by
  decide +kernel

theorem packet101 :
    packet set101 [73,187] ∧ set101.length = 18 ∧
      joinCount set101 set101 = 16 ∧ usedCount set101 set101 = 8 := by
  decide +kernel

theorem packet102 :
    packet set102 [77,85] ∧ set102.length = 16 ∧
      joinCount set102 set102 = 16 ∧ usedCount set102 set102 = 8 := by
  decide +kernel

theorem packet103 :
    packet set103 [63] ∧ set103.length = 6 ∧
      joinCount set103 set103 = 8 ∧ usedCount set103 set103 = 4 := by
  decide +kernel

theorem joined96 : Census [set96,set97,set98,set99,set100,set101,set102,set103] 118 104 52 :=
  thenCons (u := 96) (v := 96) (w := 48) packet96 <|
  thenCons (u := 86) (v := 80) (w := 40) packet97 <|
  thenCons (u := 72) (v := 64) (w := 32) packet98 <|
  thenCons (u := 52) (v := 48) (w := 24) packet99 <|
  thenCons (u := 40) (v := 40) (w := 20) packet100 <|
  thenCons (u := 22) (v := 24) (w := 12) packet101 <|
  thenCons (u := 6) (v := 8) (w := 4) packet102 <|
  thenCons (u := 0) (v := 0) (w := 0) packet103 <|
  none_left

theorem packet104 :
    packet set104 [] ∧ set104.length = 4 ∧
      joinCount set104 set104 = 0 ∧ usedCount set104 set104 = 0 := by
  decide +kernel

theorem packet105 :
    packet set105 [96,169] ∧ set105.length = 16 ∧
      joinCount set105 set105 = 16 ∧ usedCount set105 set105 = 8 := by
  decide +kernel

theorem packet106 :
    packet set106 [18] ∧ set106.length = 14 ∧
      joinCount set106 set106 = 8 ∧ usedCount set106 set106 = 4 := by
  decide +kernel

theorem packet107 :
    packet set107 [] ∧ set107.length = 18 ∧
      joinCount set107 set107 = 0 ∧ usedCount set107 set107 = 0 := by
  decide +kernel

theorem packet108 :
    packet set108 [26,152,167] ∧ set108.length = 18 ∧
      joinCount set108 set108 = 24 ∧ usedCount set108 set108 = 12 := by
  decide +kernel

theorem packet109 :
    packet set109 [40] ∧ set109.length = 10 ∧
      joinCount set109 set109 = 8 ∧ usedCount set109 set109 = 4 := by
  decide +kernel

theorem packet110 :
    packet set110 [4,5] ∧ set110.length = 20 ∧
      joinCount set110 set110 = 16 ∧ usedCount set110 set110 = 6 := by
  decide +kernel

theorem packet111 :
    packet set111 [91] ∧ set111.length = 16 ∧
      joinCount set111 set111 = 8 ∧ usedCount set111 set111 = 4 := by
  decide +kernel

theorem joined104 : Census [set104,set105,set106,set107,set108,set109,set110,set111] 116 80 38 :=
  thenCons (u := 112) (v := 80) (w := 38) packet104 <|
  thenCons (u := 96) (v := 64) (w := 30) packet105 <|
  thenCons (u := 82) (v := 56) (w := 26) packet106 <|
  thenCons (u := 64) (v := 56) (w := 26) packet107 <|
  thenCons (u := 46) (v := 32) (w := 14) packet108 <|
  thenCons (u := 36) (v := 24) (w := 10) packet109 <|
  thenCons (u := 16) (v := 8) (w := 4) packet110 <|
  thenCons (u := 0) (v := 0) (w := 0) packet111 <|
  none_left

theorem packet112 :
    packet set112 [] ∧ set112.length = 14 ∧
      joinCount set112 set112 = 0 ∧ usedCount set112 set112 = 0 := by
  decide +kernel

theorem packet113 :
    packet set113 [] ∧ set113.length = 2 ∧
      joinCount set113 set113 = 0 ∧ usedCount set113 set113 = 0 := by
  decide +kernel

theorem packet114 :
    packet set114 [] ∧ set114.length = 12 ∧
      joinCount set114 set114 = 0 ∧ usedCount set114 set114 = 0 := by
  decide +kernel

theorem packet115 :
    packet set115 [151] ∧ set115.length = 22 ∧
      joinCount set115 set115 = 8 ∧ usedCount set115 set115 = 4 := by
  decide +kernel

theorem packet116 :
    packet set116 [23,110] ∧ set116.length = 18 ∧
      joinCount set116 set116 = 16 ∧ usedCount set116 set116 = 8 := by
  decide +kernel

theorem packet117 :
    packet set117 [95,172] ∧ set117.length = 8 ∧
      joinCount set117 set117 = 16 ∧ usedCount set117 set117 = 8 := by
  decide +kernel

theorem packet118 :
    packet set118 [153,198] ∧ set118.length = 24 ∧
      joinCount set118 set118 = 16 ∧ usedCount set118 set118 = 8 := by
  decide +kernel

theorem packet119 :
    packet set119 [21] ∧ set119.length = 20 ∧
      joinCount set119 set119 = 8 ∧ usedCount set119 set119 = 4 := by
  decide +kernel

theorem joined112 : Census [set112,set113,set114,set115,set116,set117,set118,set119] 120 64 32 :=
  thenCons (u := 106) (v := 64) (w := 32) packet112 <|
  thenCons (u := 104) (v := 64) (w := 32) packet113 <|
  thenCons (u := 92) (v := 64) (w := 32) packet114 <|
  thenCons (u := 70) (v := 56) (w := 28) packet115 <|
  thenCons (u := 52) (v := 40) (w := 20) packet116 <|
  thenCons (u := 44) (v := 24) (w := 12) packet117 <|
  thenCons (u := 20) (v := 8) (w := 4) packet118 <|
  thenCons (u := 0) (v := 0) (w := 0) packet119 <|
  none_left

theorem packet120 :
    packet set120 [119] ∧ set120.length = 16 ∧
      joinCount set120 set120 = 8 ∧ usedCount set120 set120 = 4 := by
  decide +kernel

theorem packet121 :
    packet set121 [107,148,163] ∧ set121.length = 32 ∧
      joinCount set121 set121 = 24 ∧ usedCount set121 set121 = 12 := by
  decide +kernel

theorem packet122 :
    packet set122 [124,199,211] ∧ set122.length = 16 ∧
      joinCount set122 set122 = 24 ∧ usedCount set122 set122 = 12 := by
  decide +kernel

theorem packet123 :
    packet set123 [37] ∧ set123.length = 16 ∧
      joinCount set123 set123 = 8 ∧ usedCount set123 set123 = 4 := by
  decide +kernel

theorem packet124 :
    packet set124 [109,120,127] ∧ set124.length = 24 ∧
      joinCount set124 set124 = 24 ∧ usedCount set124 set124 = 12 := by
  decide +kernel

theorem packet125 :
    packet set125 [36,115] ∧ set125.length = 30 ∧
      joinCount set125 set125 = 16 ∧ usedCount set125 set125 = 8 := by
  decide +kernel

theorem packet126 :
    packet set126 [92,137] ∧ set126.length = 42 ∧
      joinCount set126 set126 = 16 ∧ usedCount set126 set126 = 8 := by
  decide +kernel

theorem packet127 :
    packet set127 [22,38,67,99,106,117,191] ∧ set127.length = 54 ∧
      joinCount set127 set127 = 56 ∧ usedCount set127 set127 = 28 := by
  decide +kernel

theorem joined120 : Census [set120,set121,set122,set123,set124,set125,set126,set127] 230 176 88 :=
  thenCons (u := 214) (v := 168) (w := 84) packet120 <|
  thenCons (u := 182) (v := 144) (w := 72) packet121 <|
  thenCons (u := 166) (v := 120) (w := 60) packet122 <|
  thenCons (u := 150) (v := 112) (w := 56) packet123 <|
  thenCons (u := 126) (v := 88) (w := 44) packet124 <|
  thenCons (u := 96) (v := 72) (w := 36) packet125 <|
  thenCons (u := 54) (v := 56) (w := 28) packet126 <|
  thenCons (u := 0) (v := 0) (w := 0) packet127 <|
  none_left

theorem full : Census bins 2350 1736 858 :=
  concatenate (u := 2188) (v := 1584) (w := 790) joined0 <|
  concatenate (u := 1978) (v := 1376) (w := 686) joined8 <|
  concatenate (u := 1820) (v := 1280) (w := 638) joined16 <|
  concatenate (u := 1666) (v := 1192) (w := 594) joined24 <|
  concatenate (u := 1520) (v := 1088) (w := 542) joined32 <|
  concatenate (u := 1376) (v := 976) (w := 486) joined40 <|
  concatenate (u := 1260) (v := 912) (w := 454) joined48 <|
  concatenate (u := 1124) (v := 832) (w := 414) joined56 <|
  concatenate (u := 998) (v := 736) (w := 366) joined64 <|
  concatenate (u := 874) (v := 664) (w := 330) joined72 <|
  concatenate (u := 736) (v := 568) (w := 282) joined80 <|
  concatenate (u := 584) (v := 424) (w := 210) joined88 <|
  concatenate (u := 466) (v := 320) (w := 158) joined96 <|
  concatenate (u := 350) (v := 240) (w := 120) joined104 <|
  concatenate (u := 230) (v := 176) (w := 88) joined112 <|
  joined120

end Xu.Tiling.Thirteen
