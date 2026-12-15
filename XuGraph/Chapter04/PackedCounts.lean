import XuGraph.Chapter04.PackedGallery
import XuGraph.Chapter04.SquaredTables.SquareChecks30
import XuGraph.Chapter04.SquaredTables.SquareChecks31

namespace Xu.Tiling.Packed

set_option maxHeartbeats 8000000

theorem atLeast21 : AtLeast 21 1 :=
  Gallery.atLeast (gallery_of_check block21_0 (by decide)) (by decide)

theorem atLeast22 : AtLeast 22 8 :=
  Gallery.atLeast (gallery_of_check block22_0 (by decide)) (by decide)

theorem atLeast23 : AtLeast 23 12 :=
  Gallery.atLeast (gallery_of_check block23_0 (by decide)) (by decide)

theorem atLeast24 : AtLeast 24 26 :=
  Gallery.atLeast (gallery_of_check block24_0 (by decide)) (by decide)

theorem atLeast25 : AtLeast 25 160 :=
  Gallery.atLeast (gallery_of_check block25_0 (by decide)) (by decide)

theorem atLeast26 : AtLeast 26 441 :=
  Gallery.atLeast (gallery_of_check block26_0 (by decide)) (by decide)

theorem atLeast27 : AtLeast 27 1152 :=
  Gallery.atLeast (Gallery.join
    (gallery_of_check block27_0 (by decide))
    (gallery_of_check block27_1 (by decide)) (by decide) (by decide)) (by decide)

theorem atLeast28 : AtLeast 28 3001 :=
  Gallery.atLeast (Gallery.join
    (Gallery.join
      (gallery_of_check block28_0 (by decide))
      (gallery_of_check block28_1 (by decide)) (by decide) (by decide))
    (Gallery.join
      (gallery_of_check block28_2 (by decide))
      (gallery_of_check block28_3 (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide)

theorem atLeast29 : AtLeast 29 7901 :=
  Gallery.atLeast (Gallery.join
    (Gallery.join
      (Gallery.join
        (gallery_of_check block29_0 (by decide))
        (gallery_of_check block29_1 (by decide)) (by decide) (by decide))
      (Gallery.join
        (gallery_of_check block29_2 (by decide))
        (Gallery.join
          (gallery_of_check block29_3 (by decide))
          (gallery_of_check block29_4 (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))
    (Gallery.join
      (Gallery.join
        (gallery_of_check block29_5 (by decide))
        (Gallery.join
          (gallery_of_check block29_6 (by decide))
          (gallery_of_check block29_7 (by decide)) (by decide) (by decide)) (by decide) (by decide))
      (Gallery.join
        (gallery_of_check block29_8 (by decide))
        (Gallery.join
          (gallery_of_check block29_9 (by decide))
          (gallery_of_check block29_10 (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide)

theorem atLeast30 : AtLeast 30 20566 :=
  Gallery.atLeast (Gallery.join
    (Gallery.join
      (Gallery.join
        (Gallery.join
          (gallery_of_check block30_0 (by decide))
          (Gallery.join
            (gallery_of_check block30_1 (by decide))
            (gallery_of_check block30_2 (by decide)) (by decide) (by decide)) (by decide) (by decide))
        (Gallery.join
          (gallery_of_check block30_3 (by decide))
          (Gallery.join
            (gallery_of_check block30_4 (by decide))
            (gallery_of_check block30_5 (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))
      (Gallery.join
        (Gallery.join
          (gallery_of_check block30_6 (by decide))
          (Gallery.join
            (gallery_of_check block30_7 (by decide))
            (gallery_of_check block30_8 (by decide)) (by decide) (by decide)) (by decide) (by decide))
        (Gallery.join
          (Gallery.join
            (gallery_of_check block30_9 (by decide))
            (gallery_of_check block30_10 (by decide)) (by decide) (by decide))
          (Gallery.join
            (gallery_of_check block30_11 (by decide))
            (gallery_of_check block30_12 (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))
    (Gallery.join
      (Gallery.join
        (Gallery.join
          (gallery_of_check block30_13 (by decide))
          (Gallery.join
            (gallery_of_check block30_14 (by decide))
            (gallery_of_check block30_15 (by decide)) (by decide) (by decide)) (by decide) (by decide))
        (Gallery.join
          (Gallery.join
            (gallery_of_check block30_16 (by decide))
            (gallery_of_check block30_17 (by decide)) (by decide) (by decide))
          (Gallery.join
            (gallery_of_check block30_18 (by decide))
            (gallery_of_check block30_19 (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))
      (Gallery.join
        (Gallery.join
          (gallery_of_check block30_20 (by decide))
          (Gallery.join
            (gallery_of_check block30_21 (by decide))
            (gallery_of_check block30_22 (by decide)) (by decide) (by decide)) (by decide) (by decide))
        (Gallery.join
          (Gallery.join
            (gallery_of_check block30_23 (by decide))
            (gallery_of_check block30_24 (by decide)) (by decide) (by decide))
          (Gallery.join
            (gallery_of_check block30_25 (by decide))
            (gallery_of_check block30_26 (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide)

theorem atLeast31 : AtLeast 31 54541 :=
  Gallery.atLeast (Gallery.join
    (Gallery.join
      (Gallery.join
        (Gallery.join
          (Gallery.join
            (Gallery.join
              (gallery_of_check block31_0 (by decide))
              (gallery_of_check block31_1 (by decide)) (by decide) (by decide))
            (Gallery.join
              (gallery_of_check block31_2 (by decide))
              (gallery_of_check block31_3 (by decide)) (by decide) (by decide)) (by decide) (by decide))
          (Gallery.join
            (Gallery.join
              (gallery_of_check block31_4 (by decide))
              (gallery_of_check block31_5 (by decide)) (by decide) (by decide))
            (Gallery.join
              (gallery_of_check block31_6 (by decide))
              (Gallery.join
                (gallery_of_check block31_7 (by decide))
                (gallery_of_check block31_8 (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))
        (Gallery.join
          (Gallery.join
            (Gallery.join
              (gallery_of_check block31_9 (by decide))
              (gallery_of_check block31_10 (by decide)) (by decide) (by decide))
            (Gallery.join
              (gallery_of_check block31_11 (by decide))
              (gallery_of_check block31_12 (by decide)) (by decide) (by decide)) (by decide) (by decide))
          (Gallery.join
            (Gallery.join
              (gallery_of_check block31_13 (by decide))
              (gallery_of_check block31_14 (by decide)) (by decide) (by decide))
            (Gallery.join
              (gallery_of_check block31_15 (by decide))
              (Gallery.join
                (gallery_of_check block31_16 (by decide))
                (gallery_of_check block31_17 (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))
      (Gallery.join
        (Gallery.join
          (Gallery.join
            (Gallery.join
              (gallery_of_check block31_18 (by decide))
              (gallery_of_check block31_19 (by decide)) (by decide) (by decide))
            (Gallery.join
              (gallery_of_check block31_20 (by decide))
              (gallery_of_check block31_21 (by decide)) (by decide) (by decide)) (by decide) (by decide))
          (Gallery.join
            (Gallery.join
              (gallery_of_check block31_22 (by decide))
              (gallery_of_check block31_23 (by decide)) (by decide) (by decide))
            (Gallery.join
              (gallery_of_check block31_24 (by decide))
              (Gallery.join
                (gallery_of_check block31_25 (by decide))
                (gallery_of_check block31_26 (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))
        (Gallery.join
          (Gallery.join
            (Gallery.join
              (gallery_of_check block31_27 (by decide))
              (gallery_of_check block31_28 (by decide)) (by decide) (by decide))
            (Gallery.join
              (gallery_of_check block31_29 (by decide))
              (gallery_of_check block31_30 (by decide)) (by decide) (by decide)) (by decide) (by decide))
          (Gallery.join
            (Gallery.join
              (gallery_of_check block31_31 (by decide))
              (gallery_of_check block31_32 (by decide)) (by decide) (by decide))
            (Gallery.join
              (gallery_of_check block31_33 (by decide))
              (Gallery.join
                (gallery_of_check block31_34 (by decide))
                (gallery_of_check block31_35 (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))
    (Gallery.join
      (Gallery.join
        (Gallery.join
          (Gallery.join
            (Gallery.join
              (gallery_of_check block31_36 (by decide))
              (gallery_of_check block31_37 (by decide)) (by decide) (by decide))
            (Gallery.join
              (gallery_of_check block31_38 (by decide))
              (gallery_of_check block31_39 (by decide)) (by decide) (by decide)) (by decide) (by decide))
          (Gallery.join
            (Gallery.join
              (gallery_of_check block31_40 (by decide))
              (gallery_of_check block31_41 (by decide)) (by decide) (by decide))
            (Gallery.join
              (gallery_of_check block31_42 (by decide))
              (Gallery.join
                (gallery_of_check block31_43 (by decide))
                (gallery_of_check block31_44 (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))
        (Gallery.join
          (Gallery.join
            (Gallery.join
              (gallery_of_check block31_45 (by decide))
              (gallery_of_check block31_46 (by decide)) (by decide) (by decide))
            (Gallery.join
              (gallery_of_check block31_47 (by decide))
              (gallery_of_check block31_48 (by decide)) (by decide) (by decide)) (by decide) (by decide))
          (Gallery.join
            (Gallery.join
              (gallery_of_check block31_49 (by decide))
              (gallery_of_check block31_50 (by decide)) (by decide) (by decide))
            (Gallery.join
              (gallery_of_check block31_51 (by decide))
              (Gallery.join
                (gallery_of_check block31_52 (by decide))
                (gallery_of_check block31_53 (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))
      (Gallery.join
        (Gallery.join
          (Gallery.join
            (Gallery.join
              (gallery_of_check block31_54 (by decide))
              (gallery_of_check block31_55 (by decide)) (by decide) (by decide))
            (Gallery.join
              (gallery_of_check block31_56 (by decide))
              (gallery_of_check block31_57 (by decide)) (by decide) (by decide)) (by decide) (by decide))
          (Gallery.join
            (Gallery.join
              (gallery_of_check block31_58 (by decide))
              (gallery_of_check block31_59 (by decide)) (by decide) (by decide))
            (Gallery.join
              (gallery_of_check block31_60 (by decide))
              (Gallery.join
                (gallery_of_check block31_61 (by decide))
                (gallery_of_check block31_62 (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))
        (Gallery.join
          (Gallery.join
            (Gallery.join
              (gallery_of_check block31_63 (by decide))
              (gallery_of_check block31_64 (by decide)) (by decide) (by decide))
            (Gallery.join
              (gallery_of_check block31_65 (by decide))
              (gallery_of_check block31_66 (by decide)) (by decide) (by decide)) (by decide) (by decide))
          (Gallery.join
            (Gallery.join
              (gallery_of_check block31_67 (by decide))
              (gallery_of_check block31_68 (by decide)) (by decide) (by decide))
            (Gallery.join
              (gallery_of_check block31_69 (by decide))
              (Gallery.join
                (gallery_of_check block31_70 (by decide))
                (gallery_of_check block31_71 (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide)

theorem lower : ∀ q ∈ table43, AtLeast q.1 q.2 := by
  intro q h
  simp only [table43,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact atLeast21
  · exact atLeast22
  · exact atLeast23
  · exact atLeast24
  · exact atLeast25
  · exact atLeast26
  · exact atLeast27
  · exact atLeast28
  · exact atLeast29
  · exact atLeast30
  · exact atLeast31

def sheets21 : List (ℕ × ℕ × List Piece) := [
  (1,width21_0,tiles21_0)]

def sheets22 : List (ℕ × ℕ × List Piece) := [
  (8,width22_0,tiles22_0)]

def sheets23 : List (ℕ × ℕ × List Piece) := [
  (12,width23_0,tiles23_0)]

def sheets24 : List (ℕ × ℕ × List Piece) := [
  (26,width24_0,tiles24_0)]

def sheets25 : List (ℕ × ℕ × List Piece) := [
  (160,width25_0,tiles25_0)]

def sheets26 : List (ℕ × ℕ × List Piece) := [
  (441,width26_0,tiles26_0)]

def sheets27 : List (ℕ × ℕ × List Piece) := [
  (576,width27_0,tiles27_0),
  (576,width27_1,tiles27_1)]

def sheets28 : List (ℕ × ℕ × List Piece) := [
  (750,width28_0,tiles28_0),
  (750,width28_1,tiles28_1),
  (750,width28_2,tiles28_2),
  (751,width28_3,tiles28_3)]

def sheets29 : List (ℕ × ℕ × List Piece) := [
  (718,width29_0,tiles29_0),
  (718,width29_1,tiles29_1),
  (718,width29_2,tiles29_2),
  (719,width29_3,tiles29_3),
  (718,width29_4,tiles29_4),
  (718,width29_5,tiles29_5),
  (718,width29_6,tiles29_6),
  (719,width29_7,tiles29_7),
  (718,width29_8,tiles29_8),
  (718,width29_9,tiles29_9),
  (719,width29_10,tiles29_10)]

def sheets30 : List (ℕ × ℕ × List Piece) := [
  (761,width30_0,tiles30_0),
  (762,width30_1,tiles30_1),
  (762,width30_2,tiles30_2),
  (761,width30_3,tiles30_3),
  (762,width30_4,tiles30_4),
  (762,width30_5,tiles30_5),
  (761,width30_6,tiles30_6),
  (762,width30_7,tiles30_7),
  (762,width30_8,tiles30_8),
  (762,width30_9,tiles30_9),
  (761,width30_10,tiles30_10),
  (762,width30_11,tiles30_11),
  (762,width30_12,tiles30_12),
  (761,width30_13,tiles30_13),
  (762,width30_14,tiles30_14),
  (762,width30_15,tiles30_15),
  (761,width30_16,tiles30_16),
  (762,width30_17,tiles30_17),
  (762,width30_18,tiles30_18),
  (762,width30_19,tiles30_19),
  (761,width30_20,tiles30_20),
  (762,width30_21,tiles30_21),
  (762,width30_22,tiles30_22),
  (761,width30_23,tiles30_23),
  (762,width30_24,tiles30_24),
  (762,width30_25,tiles30_25),
  (762,width30_26,tiles30_26)]

def sheets31 : List (ℕ × ℕ × List Piece) := [
  (757,width31_0,tiles31_0),
  (758,width31_1,tiles31_1),
  (757,width31_2,tiles31_2),
  (758,width31_3,tiles31_3),
  (757,width31_4,tiles31_4),
  (758,width31_5,tiles31_5),
  (757,width31_6,tiles31_6),
  (758,width31_7,tiles31_7),
  (757,width31_8,tiles31_8),
  (758,width31_9,tiles31_9),
  (757,width31_10,tiles31_10),
  (758,width31_11,tiles31_11),
  (757,width31_12,tiles31_12),
  (758,width31_13,tiles31_13),
  (757,width31_14,tiles31_14),
  (758,width31_15,tiles31_15),
  (757,width31_16,tiles31_16),
  (758,width31_17,tiles31_17),
  (757,width31_18,tiles31_18),
  (758,width31_19,tiles31_19),
  (757,width31_20,tiles31_20),
  (758,width31_21,tiles31_21),
  (757,width31_22,tiles31_22),
  (758,width31_23,tiles31_23),
  (757,width31_24,tiles31_24),
  (758,width31_25,tiles31_25),
  (757,width31_26,tiles31_26),
  (758,width31_27,tiles31_27),
  (757,width31_28,tiles31_28),
  (758,width31_29,tiles31_29),
  (757,width31_30,tiles31_30),
  (758,width31_31,tiles31_31),
  (757,width31_32,tiles31_32),
  (758,width31_33,tiles31_33),
  (757,width31_34,tiles31_34),
  (758,width31_35,tiles31_35),
  (758,width31_36,tiles31_36),
  (757,width31_37,tiles31_37),
  (758,width31_38,tiles31_38),
  (757,width31_39,tiles31_39),
  (758,width31_40,tiles31_40),
  (757,width31_41,tiles31_41),
  (758,width31_42,tiles31_42),
  (757,width31_43,tiles31_43),
  (758,width31_44,tiles31_44),
  (757,width31_45,tiles31_45),
  (758,width31_46,tiles31_46),
  (757,width31_47,tiles31_47),
  (758,width31_48,tiles31_48),
  (757,width31_49,tiles31_49),
  (758,width31_50,tiles31_50),
  (757,width31_51,tiles31_51),
  (758,width31_52,tiles31_52),
  (757,width31_53,tiles31_53),
  (758,width31_54,tiles31_54),
  (757,width31_55,tiles31_55),
  (758,width31_56,tiles31_56),
  (757,width31_57,tiles31_57),
  (758,width31_58,tiles31_58),
  (757,width31_59,tiles31_59),
  (758,width31_60,tiles31_60),
  (757,width31_61,tiles31_61),
  (758,width31_62,tiles31_62),
  (757,width31_63,tiles31_63),
  (758,width31_64,tiles31_64),
  (757,width31_65,tiles31_65),
  (758,width31_66,tiles31_66),
  (757,width31_67,tiles31_67),
  (758,width31_68,tiles31_68),
  (757,width31_69,tiles31_69),
  (758,width31_70,tiles31_70),
  (758,width31_71,tiles31_71)]

def orders : List (ℕ × List (ℕ × ℕ × List Piece)) := [
  (21,sheets21),
  (22,sheets22),
  (23,sheets23),
  (24,sheets24),
  (25,sheets25),
  (26,sheets26),
  (27,sheets27),
  (28,sheets28),
  (29,sheets29),
  (30,sheets30),
  (31,sheets31)]

end Xu.Tiling.Packed
