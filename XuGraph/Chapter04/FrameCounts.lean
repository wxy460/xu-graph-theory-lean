import XuGraph.Chapter04.FrameBatch
import XuGraph.Chapter04.RectangleTables.FrameChecks50
import XuGraph.Chapter04.RectangleTables.FrameChecks51

namespace Xu.Tiling.Frame

set_option maxHeartbeats 8000000

theorem atLeast13 : AtLeast 13 213 :=
  Batch.atLeast (batch_of_check block13_0 (by decide)) (by decide)

theorem atLeast14 : AtLeast 14 744 :=
  Batch.atLeast (batch_of_check block14_0 (by decide)) (by decide)

theorem atLeast15 : AtLeast 15 2609 :=
  Batch.atLeast (Batch.join
    (Batch.join
      (batch_of_check block15_0 (by decide))
      (batch_of_check block15_1 (by decide)) (by decide) (by decide))
    (Batch.join
      (batch_of_check block15_2 (by decide))
      (batch_of_check block15_3 (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide)

theorem atLeast16 : AtLeast 16 9016 :=
  Batch.atLeast (Batch.join
    (Batch.join
      (Batch.join
        (batch_of_check block16_0 (by decide))
        (Batch.join
          (batch_of_check block16_1 (by decide))
          (batch_of_check block16_2 (by decide)) (by decide) (by decide)) (by decide) (by decide))
      (Batch.join
        (batch_of_check block16_3 (by decide))
        (Batch.join
          (batch_of_check block16_4 (by decide))
          (batch_of_check block16_5 (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))
    (Batch.join
      (Batch.join
        (batch_of_check block16_6 (by decide))
        (Batch.join
          (batch_of_check block16_7 (by decide))
          (batch_of_check block16_8 (by decide)) (by decide) (by decide)) (by decide) (by decide))
      (Batch.join
        (batch_of_check block16_9 (by decide))
        (Batch.join
          (batch_of_check block16_10 (by decide))
          (batch_of_check block16_11 (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide)

theorem atLeast17 : AtLeast 17 31426 :=
  Batch.atLeast (Batch.join
    (Batch.join
      (Batch.join
        (Batch.join
          (Batch.join
            (batch_of_check block17_0 (by decide))
            (batch_of_check block17_1 (by decide)) (by decide) (by decide))
          (Batch.join
            (batch_of_check block17_2 (by decide))
            (Batch.join
              (batch_of_check block17_3 (by decide))
              (batch_of_check block17_4 (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))
        (Batch.join
          (Batch.join
            (batch_of_check block17_5 (by decide))
            (batch_of_check block17_6 (by decide)) (by decide) (by decide))
          (Batch.join
            (batch_of_check block17_7 (by decide))
            (Batch.join
              (batch_of_check block17_8 (by decide))
              (batch_of_check block17_9 (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))
      (Batch.join
        (Batch.join
          (Batch.join
            (batch_of_check block17_10 (by decide))
            (batch_of_check block17_11 (by decide)) (by decide) (by decide))
          (Batch.join
            (batch_of_check block17_12 (by decide))
            (Batch.join
              (batch_of_check block17_13 (by decide))
              (batch_of_check block17_14 (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))
        (Batch.join
          (Batch.join
            (batch_of_check block17_15 (by decide))
            (batch_of_check block17_16 (by decide)) (by decide) (by decide))
          (Batch.join
            (batch_of_check block17_17 (by decide))
            (Batch.join
              (batch_of_check block17_18 (by decide))
              (batch_of_check block17_19 (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))
    (Batch.join
      (Batch.join
        (Batch.join
          (Batch.join
            (batch_of_check block17_20 (by decide))
            (batch_of_check block17_21 (by decide)) (by decide) (by decide))
          (Batch.join
            (batch_of_check block17_22 (by decide))
            (Batch.join
              (batch_of_check block17_23 (by decide))
              (batch_of_check block17_24 (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))
        (Batch.join
          (Batch.join
            (batch_of_check block17_25 (by decide))
            (batch_of_check block17_26 (by decide)) (by decide) (by decide))
          (Batch.join
            (batch_of_check block17_27 (by decide))
            (Batch.join
              (batch_of_check block17_28 (by decide))
              (batch_of_check block17_29 (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))
      (Batch.join
        (Batch.join
          (Batch.join
            (batch_of_check block17_30 (by decide))
            (batch_of_check block17_31 (by decide)) (by decide) (by decide))
          (Batch.join
            (batch_of_check block17_32 (by decide))
            (Batch.join
              (batch_of_check block17_33 (by decide))
              (batch_of_check block17_34 (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))
        (Batch.join
          (Batch.join
            (batch_of_check block17_35 (by decide))
            (Batch.join
              (batch_of_check block17_36 (by decide))
              (batch_of_check block17_37 (by decide)) (by decide) (by decide)) (by decide) (by decide))
          (Batch.join
            (batch_of_check block17_38 (by decide))
            (Batch.join
              (batch_of_check block17_39 (by decide))
              (batch_of_check block17_40 (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide)

theorem atLeast18 : AtLeast 18 110381 :=
  Batch.atLeast (Batch.join
    (Batch.join
      (Batch.join
        (Batch.join
          (Batch.join
            (Batch.join
              (Batch.join
                (batch_of_check block18_0 (by decide))
                (batch_of_check block18_1 (by decide)) (by decide) (by decide))
              (Batch.join
                (batch_of_check block18_2 (by decide))
                (batch_of_check block18_3 (by decide)) (by decide) (by decide)) (by decide) (by decide))
            (Batch.join
              (Batch.join
                (batch_of_check block18_4 (by decide))
                (batch_of_check block18_5 (by decide)) (by decide) (by decide))
              (Batch.join
                (batch_of_check block18_6 (by decide))
                (Batch.join
                  (batch_of_check block18_7 (by decide))
                  (batch_of_check block18_8 (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))
          (Batch.join
            (Batch.join
              (Batch.join
                (batch_of_check block18_9 (by decide))
                (batch_of_check block18_10 (by decide)) (by decide) (by decide))
              (Batch.join
                (batch_of_check block18_11 (by decide))
                (batch_of_check block18_12 (by decide)) (by decide) (by decide)) (by decide) (by decide))
            (Batch.join
              (Batch.join
                (batch_of_check block18_13 (by decide))
                (batch_of_check block18_14 (by decide)) (by decide) (by decide))
              (Batch.join
                (batch_of_check block18_15 (by decide))
                (Batch.join
                  (batch_of_check block18_16 (by decide))
                  (batch_of_check block18_17 (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))
        (Batch.join
          (Batch.join
            (Batch.join
              (Batch.join
                (batch_of_check block18_18 (by decide))
                (batch_of_check block18_19 (by decide)) (by decide) (by decide))
              (Batch.join
                (batch_of_check block18_20 (by decide))
                (batch_of_check block18_21 (by decide)) (by decide) (by decide)) (by decide) (by decide))
            (Batch.join
              (Batch.join
                (batch_of_check block18_22 (by decide))
                (batch_of_check block18_23 (by decide)) (by decide) (by decide))
              (Batch.join
                (batch_of_check block18_24 (by decide))
                (Batch.join
                  (batch_of_check block18_25 (by decide))
                  (batch_of_check block18_26 (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))
          (Batch.join
            (Batch.join
              (Batch.join
                (batch_of_check block18_27 (by decide))
                (batch_of_check block18_28 (by decide)) (by decide) (by decide))
              (Batch.join
                (batch_of_check block18_29 (by decide))
                (batch_of_check block18_30 (by decide)) (by decide) (by decide)) (by decide) (by decide))
            (Batch.join
              (Batch.join
                (batch_of_check block18_31 (by decide))
                (batch_of_check block18_32 (by decide)) (by decide) (by decide))
              (Batch.join
                (batch_of_check block18_33 (by decide))
                (Batch.join
                  (batch_of_check block18_34 (by decide))
                  (batch_of_check block18_35 (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))
      (Batch.join
        (Batch.join
          (Batch.join
            (Batch.join
              (Batch.join
                (batch_of_check block18_36 (by decide))
                (batch_of_check block18_37 (by decide)) (by decide) (by decide))
              (Batch.join
                (batch_of_check block18_38 (by decide))
                (batch_of_check block18_39 (by decide)) (by decide) (by decide)) (by decide) (by decide))
            (Batch.join
              (Batch.join
                (batch_of_check block18_40 (by decide))
                (batch_of_check block18_41 (by decide)) (by decide) (by decide))
              (Batch.join
                (batch_of_check block18_42 (by decide))
                (Batch.join
                  (batch_of_check block18_43 (by decide))
                  (batch_of_check block18_44 (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))
          (Batch.join
            (Batch.join
              (Batch.join
                (batch_of_check block18_45 (by decide))
                (batch_of_check block18_46 (by decide)) (by decide) (by decide))
              (Batch.join
                (batch_of_check block18_47 (by decide))
                (batch_of_check block18_48 (by decide)) (by decide) (by decide)) (by decide) (by decide))
            (Batch.join
              (Batch.join
                (batch_of_check block18_49 (by decide))
                (batch_of_check block18_50 (by decide)) (by decide) (by decide))
              (Batch.join
                (batch_of_check block18_51 (by decide))
                (Batch.join
                  (batch_of_check block18_52 (by decide))
                  (batch_of_check block18_53 (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))
        (Batch.join
          (Batch.join
            (Batch.join
              (Batch.join
                (batch_of_check block18_54 (by decide))
                (batch_of_check block18_55 (by decide)) (by decide) (by decide))
              (Batch.join
                (batch_of_check block18_56 (by decide))
                (batch_of_check block18_57 (by decide)) (by decide) (by decide)) (by decide) (by decide))
            (Batch.join
              (Batch.join
                (batch_of_check block18_58 (by decide))
                (batch_of_check block18_59 (by decide)) (by decide) (by decide))
              (Batch.join
                (batch_of_check block18_60 (by decide))
                (Batch.join
                  (batch_of_check block18_61 (by decide))
                  (batch_of_check block18_62 (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))
          (Batch.join
            (Batch.join
              (Batch.join
                (batch_of_check block18_63 (by decide))
                (batch_of_check block18_64 (by decide)) (by decide) (by decide))
              (Batch.join
                (batch_of_check block18_65 (by decide))
                (batch_of_check block18_66 (by decide)) (by decide) (by decide)) (by decide) (by decide))
            (Batch.join
              (Batch.join
                (batch_of_check block18_67 (by decide))
                (batch_of_check block18_68 (by decide)) (by decide) (by decide))
              (Batch.join
                (batch_of_check block18_69 (by decide))
                (Batch.join
                  (batch_of_check block18_70 (by decide))
                  (batch_of_check block18_71 (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))
    (Batch.join
      (Batch.join
        (Batch.join
          (Batch.join
            (Batch.join
              (Batch.join
                (batch_of_check block18_72 (by decide))
                (batch_of_check block18_73 (by decide)) (by decide) (by decide))
              (Batch.join
                (batch_of_check block18_74 (by decide))
                (batch_of_check block18_75 (by decide)) (by decide) (by decide)) (by decide) (by decide))
            (Batch.join
              (Batch.join
                (batch_of_check block18_76 (by decide))
                (batch_of_check block18_77 (by decide)) (by decide) (by decide))
              (Batch.join
                (batch_of_check block18_78 (by decide))
                (Batch.join
                  (batch_of_check block18_79 (by decide))
                  (batch_of_check block18_80 (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))
          (Batch.join
            (Batch.join
              (Batch.join
                (batch_of_check block18_81 (by decide))
                (batch_of_check block18_82 (by decide)) (by decide) (by decide))
              (Batch.join
                (batch_of_check block18_83 (by decide))
                (batch_of_check block18_84 (by decide)) (by decide) (by decide)) (by decide) (by decide))
            (Batch.join
              (Batch.join
                (batch_of_check block18_85 (by decide))
                (batch_of_check block18_86 (by decide)) (by decide) (by decide))
              (Batch.join
                (batch_of_check block18_87 (by decide))
                (Batch.join
                  (batch_of_check block18_88 (by decide))
                  (batch_of_check block18_89 (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))
        (Batch.join
          (Batch.join
            (Batch.join
              (Batch.join
                (batch_of_check block18_90 (by decide))
                (batch_of_check block18_91 (by decide)) (by decide) (by decide))
              (Batch.join
                (batch_of_check block18_92 (by decide))
                (batch_of_check block18_93 (by decide)) (by decide) (by decide)) (by decide) (by decide))
            (Batch.join
              (Batch.join
                (batch_of_check block18_94 (by decide))
                (batch_of_check block18_95 (by decide)) (by decide) (by decide))
              (Batch.join
                (batch_of_check block18_96 (by decide))
                (Batch.join
                  (batch_of_check block18_97 (by decide))
                  (batch_of_check block18_98 (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))
          (Batch.join
            (Batch.join
              (Batch.join
                (batch_of_check block18_99 (by decide))
                (batch_of_check block18_100 (by decide)) (by decide) (by decide))
              (Batch.join
                (batch_of_check block18_101 (by decide))
                (batch_of_check block18_102 (by decide)) (by decide) (by decide)) (by decide) (by decide))
            (Batch.join
              (Batch.join
                (batch_of_check block18_103 (by decide))
                (batch_of_check block18_104 (by decide)) (by decide) (by decide))
              (Batch.join
                (batch_of_check block18_105 (by decide))
                (Batch.join
                  (batch_of_check block18_106 (by decide))
                  (batch_of_check block18_107 (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))
      (Batch.join
        (Batch.join
          (Batch.join
            (Batch.join
              (Batch.join
                (batch_of_check block18_108 (by decide))
                (batch_of_check block18_109 (by decide)) (by decide) (by decide))
              (Batch.join
                (batch_of_check block18_110 (by decide))
                (batch_of_check block18_111 (by decide)) (by decide) (by decide)) (by decide) (by decide))
            (Batch.join
              (Batch.join
                (batch_of_check block18_112 (by decide))
                (batch_of_check block18_113 (by decide)) (by decide) (by decide))
              (Batch.join
                (batch_of_check block18_114 (by decide))
                (Batch.join
                  (batch_of_check block18_115 (by decide))
                  (batch_of_check block18_116 (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))
          (Batch.join
            (Batch.join
              (Batch.join
                (batch_of_check block18_117 (by decide))
                (batch_of_check block18_118 (by decide)) (by decide) (by decide))
              (Batch.join
                (batch_of_check block18_119 (by decide))
                (batch_of_check block18_120 (by decide)) (by decide) (by decide)) (by decide) (by decide))
            (Batch.join
              (Batch.join
                (batch_of_check block18_121 (by decide))
                (batch_of_check block18_122 (by decide)) (by decide) (by decide))
              (Batch.join
                (batch_of_check block18_123 (by decide))
                (Batch.join
                  (batch_of_check block18_124 (by decide))
                  (batch_of_check block18_125 (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))
        (Batch.join
          (Batch.join
            (Batch.join
              (Batch.join
                (batch_of_check block18_126 (by decide))
                (batch_of_check block18_127 (by decide)) (by decide) (by decide))
              (Batch.join
                (batch_of_check block18_128 (by decide))
                (batch_of_check block18_129 (by decide)) (by decide) (by decide)) (by decide) (by decide))
            (Batch.join
              (Batch.join
                (batch_of_check block18_130 (by decide))
                (batch_of_check block18_131 (by decide)) (by decide) (by decide))
              (Batch.join
                (batch_of_check block18_132 (by decide))
                (Batch.join
                  (batch_of_check block18_133 (by decide))
                  (batch_of_check block18_134 (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))
          (Batch.join
            (Batch.join
              (Batch.join
                (batch_of_check block18_135 (by decide))
                (batch_of_check block18_136 (by decide)) (by decide) (by decide))
              (Batch.join
                (batch_of_check block18_137 (by decide))
                (batch_of_check block18_138 (by decide)) (by decide) (by decide)) (by decide) (by decide))
            (Batch.join
              (Batch.join
                (batch_of_check block18_139 (by decide))
                (batch_of_check block18_140 (by decide)) (by decide) (by decide))
              (Batch.join
                (batch_of_check block18_141 (by decide))
                (Batch.join
                  (batch_of_check block18_142 (by decide))
                  (batch_of_check block18_143 (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide)

def frameBounds : List (ℕ × ℕ) :=
  [(13,213),(14,744),(15,2609),(16,9016),(17,31426),(18,110381)]

theorem lower : ∀ q ∈ frameBounds, AtLeast q.1 q.2 := by
  intro q h
  simp only [frameBounds,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact atLeast13
  · exact atLeast14
  · exact atLeast15
  · exact atLeast16
  · exact atLeast17
  · exact atLeast18

def sheets13 : List (ℕ × ℕ × ℕ × List Piece) := [
  (213,width13_0,height13_0,tiles13_0)]

def sheets14 : List (ℕ × ℕ × ℕ × List Piece) := [
  (744,width14_0,height14_0,tiles14_0)]

def sheets15 : List (ℕ × ℕ × ℕ × List Piece) := [
  (652,width15_0,height15_0,tiles15_0),
  (652,width15_1,height15_1,tiles15_1),
  (652,width15_2,height15_2,tiles15_2),
  (653,width15_3,height15_3,tiles15_3)]

def sheets16 : List (ℕ × ℕ × ℕ × List Piece) := [
  (751,width16_0,height16_0,tiles16_0),
  (751,width16_1,height16_1,tiles16_1),
  (752,width16_2,height16_2,tiles16_2),
  (751,width16_3,height16_3,tiles16_3),
  (751,width16_4,height16_4,tiles16_4),
  (752,width16_5,height16_5,tiles16_5),
  (751,width16_6,height16_6,tiles16_6),
  (751,width16_7,height16_7,tiles16_7),
  (752,width16_8,height16_8,tiles16_8),
  (751,width16_9,height16_9,tiles16_9),
  (751,width16_10,height16_10,tiles16_10),
  (752,width16_11,height16_11,tiles16_11)]

def sheets17 : List (ℕ × ℕ × ℕ × List Piece) := [
  (766,width17_0,height17_0,tiles17_0),
  (766,width17_1,height17_1,tiles17_1),
  (767,width17_2,height17_2,tiles17_2),
  (766,width17_3,height17_3,tiles17_3),
  (767,width17_4,height17_4,tiles17_4),
  (766,width17_5,height17_5,tiles17_5),
  (767,width17_6,height17_6,tiles17_6),
  (766,width17_7,height17_7,tiles17_7),
  (767,width17_8,height17_8,tiles17_8),
  (766,width17_9,height17_9,tiles17_9),
  (767,width17_10,height17_10,tiles17_10),
  (766,width17_11,height17_11,tiles17_11),
  (767,width17_12,height17_12,tiles17_12),
  (766,width17_13,height17_13,tiles17_13),
  (767,width17_14,height17_14,tiles17_14),
  (766,width17_15,height17_15,tiles17_15),
  (767,width17_16,height17_16,tiles17_16),
  (766,width17_17,height17_17,tiles17_17),
  (767,width17_18,height17_18,tiles17_18),
  (766,width17_19,height17_19,tiles17_19),
  (767,width17_20,height17_20,tiles17_20),
  (766,width17_21,height17_21,tiles17_21),
  (767,width17_22,height17_22,tiles17_22),
  (766,width17_23,height17_23,tiles17_23),
  (767,width17_24,height17_24,tiles17_24),
  (766,width17_25,height17_25,tiles17_25),
  (767,width17_26,height17_26,tiles17_26),
  (766,width17_27,height17_27,tiles17_27),
  (767,width17_28,height17_28,tiles17_28),
  (766,width17_29,height17_29,tiles17_29),
  (767,width17_30,height17_30,tiles17_30),
  (766,width17_31,height17_31,tiles17_31),
  (767,width17_32,height17_32,tiles17_32),
  (766,width17_33,height17_33,tiles17_33),
  (767,width17_34,height17_34,tiles17_34),
  (766,width17_35,height17_35,tiles17_35),
  (767,width17_36,height17_36,tiles17_36),
  (766,width17_37,height17_37,tiles17_37),
  (767,width17_38,height17_38,tiles17_38),
  (766,width17_39,height17_39,tiles17_39),
  (767,width17_40,height17_40,tiles17_40)]

def sheets18 : List (ℕ × ℕ × ℕ × List Piece) := [
  (766,width18_0,height18_0,tiles18_0),
  (767,width18_1,height18_1,tiles18_1),
  (766,width18_2,height18_2,tiles18_2),
  (767,width18_3,height18_3,tiles18_3),
  (766,width18_4,height18_4,tiles18_4),
  (767,width18_5,height18_5,tiles18_5),
  (766,width18_6,height18_6,tiles18_6),
  (767,width18_7,height18_7,tiles18_7),
  (766,width18_8,height18_8,tiles18_8),
  (767,width18_9,height18_9,tiles18_9),
  (766,width18_10,height18_10,tiles18_10),
  (767,width18_11,height18_11,tiles18_11),
  (766,width18_12,height18_12,tiles18_12),
  (767,width18_13,height18_13,tiles18_13),
  (767,width18_14,height18_14,tiles18_14),
  (766,width18_15,height18_15,tiles18_15),
  (767,width18_16,height18_16,tiles18_16),
  (766,width18_17,height18_17,tiles18_17),
  (767,width18_18,height18_18,tiles18_18),
  (766,width18_19,height18_19,tiles18_19),
  (767,width18_20,height18_20,tiles18_20),
  (766,width18_21,height18_21,tiles18_21),
  (767,width18_22,height18_22,tiles18_22),
  (766,width18_23,height18_23,tiles18_23),
  (767,width18_24,height18_24,tiles18_24),
  (766,width18_25,height18_25,tiles18_25),
  (767,width18_26,height18_26,tiles18_26),
  (766,width18_27,height18_27,tiles18_27),
  (767,width18_28,height18_28,tiles18_28),
  (767,width18_29,height18_29,tiles18_29),
  (766,width18_30,height18_30,tiles18_30),
  (767,width18_31,height18_31,tiles18_31),
  (766,width18_32,height18_32,tiles18_32),
  (767,width18_33,height18_33,tiles18_33),
  (766,width18_34,height18_34,tiles18_34),
  (767,width18_35,height18_35,tiles18_35),
  (766,width18_36,height18_36,tiles18_36),
  (767,width18_37,height18_37,tiles18_37),
  (766,width18_38,height18_38,tiles18_38),
  (767,width18_39,height18_39,tiles18_39),
  (766,width18_40,height18_40,tiles18_40),
  (767,width18_41,height18_41,tiles18_41),
  (766,width18_42,height18_42,tiles18_42),
  (767,width18_43,height18_43,tiles18_43),
  (767,width18_44,height18_44,tiles18_44),
  (766,width18_45,height18_45,tiles18_45),
  (767,width18_46,height18_46,tiles18_46),
  (766,width18_47,height18_47,tiles18_47),
  (767,width18_48,height18_48,tiles18_48),
  (766,width18_49,height18_49,tiles18_49),
  (767,width18_50,height18_50,tiles18_50),
  (766,width18_51,height18_51,tiles18_51),
  (767,width18_52,height18_52,tiles18_52),
  (766,width18_53,height18_53,tiles18_53),
  (767,width18_54,height18_54,tiles18_54),
  (766,width18_55,height18_55,tiles18_55),
  (767,width18_56,height18_56,tiles18_56),
  (767,width18_57,height18_57,tiles18_57),
  (766,width18_58,height18_58,tiles18_58),
  (767,width18_59,height18_59,tiles18_59),
  (766,width18_60,height18_60,tiles18_60),
  (767,width18_61,height18_61,tiles18_61),
  (766,width18_62,height18_62,tiles18_62),
  (767,width18_63,height18_63,tiles18_63),
  (766,width18_64,height18_64,tiles18_64),
  (767,width18_65,height18_65,tiles18_65),
  (766,width18_66,height18_66,tiles18_66),
  (767,width18_67,height18_67,tiles18_67),
  (766,width18_68,height18_68,tiles18_68),
  (767,width18_69,height18_69,tiles18_69),
  (766,width18_70,height18_70,tiles18_70),
  (767,width18_71,height18_71,tiles18_71),
  (767,width18_72,height18_72,tiles18_72),
  (766,width18_73,height18_73,tiles18_73),
  (767,width18_74,height18_74,tiles18_74),
  (766,width18_75,height18_75,tiles18_75),
  (767,width18_76,height18_76,tiles18_76),
  (766,width18_77,height18_77,tiles18_77),
  (767,width18_78,height18_78,tiles18_78),
  (766,width18_79,height18_79,tiles18_79),
  (767,width18_80,height18_80,tiles18_80),
  (766,width18_81,height18_81,tiles18_81),
  (767,width18_82,height18_82,tiles18_82),
  (766,width18_83,height18_83,tiles18_83),
  (767,width18_84,height18_84,tiles18_84),
  (766,width18_85,height18_85,tiles18_85),
  (767,width18_86,height18_86,tiles18_86),
  (767,width18_87,height18_87,tiles18_87),
  (766,width18_88,height18_88,tiles18_88),
  (767,width18_89,height18_89,tiles18_89),
  (766,width18_90,height18_90,tiles18_90),
  (767,width18_91,height18_91,tiles18_91),
  (766,width18_92,height18_92,tiles18_92),
  (767,width18_93,height18_93,tiles18_93),
  (766,width18_94,height18_94,tiles18_94),
  (767,width18_95,height18_95,tiles18_95),
  (766,width18_96,height18_96,tiles18_96),
  (767,width18_97,height18_97,tiles18_97),
  (766,width18_98,height18_98,tiles18_98),
  (767,width18_99,height18_99,tiles18_99),
  (767,width18_100,height18_100,tiles18_100),
  (766,width18_101,height18_101,tiles18_101),
  (767,width18_102,height18_102,tiles18_102),
  (766,width18_103,height18_103,tiles18_103),
  (767,width18_104,height18_104,tiles18_104),
  (766,width18_105,height18_105,tiles18_105),
  (767,width18_106,height18_106,tiles18_106),
  (766,width18_107,height18_107,tiles18_107),
  (767,width18_108,height18_108,tiles18_108),
  (766,width18_109,height18_109,tiles18_109),
  (767,width18_110,height18_110,tiles18_110),
  (766,width18_111,height18_111,tiles18_111),
  (767,width18_112,height18_112,tiles18_112),
  (766,width18_113,height18_113,tiles18_113),
  (767,width18_114,height18_114,tiles18_114),
  (767,width18_115,height18_115,tiles18_115),
  (766,width18_116,height18_116,tiles18_116),
  (767,width18_117,height18_117,tiles18_117),
  (766,width18_118,height18_118,tiles18_118),
  (767,width18_119,height18_119,tiles18_119),
  (766,width18_120,height18_120,tiles18_120),
  (767,width18_121,height18_121,tiles18_121),
  (766,width18_122,height18_122,tiles18_122),
  (767,width18_123,height18_123,tiles18_123),
  (766,width18_124,height18_124,tiles18_124),
  (767,width18_125,height18_125,tiles18_125),
  (766,width18_126,height18_126,tiles18_126),
  (767,width18_127,height18_127,tiles18_127),
  (766,width18_128,height18_128,tiles18_128),
  (767,width18_129,height18_129,tiles18_129),
  (767,width18_130,height18_130,tiles18_130),
  (766,width18_131,height18_131,tiles18_131),
  (767,width18_132,height18_132,tiles18_132),
  (766,width18_133,height18_133,tiles18_133),
  (767,width18_134,height18_134,tiles18_134),
  (766,width18_135,height18_135,tiles18_135),
  (767,width18_136,height18_136,tiles18_136),
  (766,width18_137,height18_137,tiles18_137),
  (767,width18_138,height18_138,tiles18_138),
  (766,width18_139,height18_139,tiles18_139),
  (767,width18_140,height18_140,tiles18_140),
  (766,width18_141,height18_141,tiles18_141),
  (767,width18_142,height18_142,tiles18_142),
  (767,width18_143,height18_143,tiles18_143)]

def orders : List (ℕ × List (ℕ × ℕ × ℕ × List Piece)) := [
  (13,sheets13),
  (14,sheets14),
  (15,sheets15),
  (16,sheets16),
  (17,sheets17),
  (18,sheets18)]

end Xu.Tiling.Frame
