import XuGraph.Chapter01.MooreWitnesses

namespace Xu
open Finset Matrix
open scoped Classical
noncomputable section
namespace UGraph

namespace HoffmanSingleton

abbrev Point := Fin 50

def rows (x : Point) : ℕ :=
  ([36319350751250, 72638701502469, 145277403004938, 290554806009876, 581109612019721,
    571885666435648, 53055798116512, 72026735771968, 142988319654528, 285943353311520,
    284228084320256, 567391016719360, 44066498684928, 88099711373312, 142114562253824,
    158407017955328, 282729174433792, 565425062871040, 40134590988288, 79204029071360,
    75058900893696, 150084483284992, 299103814680576, 564122768900096, 37529970540544,
    403735585, 807471170, 574754948, 109322504, 218645008,
    12887138817, 25774276642, 18262524996, 3238037640, 6443569424,
    412321581313, 824642146818, 584132403236, 103080411208, 206160790672,
    13194148003969, 26388295976194, 18691698985476, 3298537508904, 6597074002000,
    422212482109505, 844424931713154, 598134327656708, 105553120527880, 211106241054768] : List ℕ).get x

def linked (x y : Point) : Bool := (rows x).testBit y.val

def raw : SimpleGraph Point where
  Adj x y := linked x y = true
  symm := by
    change ∀ ⦃x y⦄, linked x y = true → linked y x = true
    decide +kernel
  loopless := ⟨by
    change ∀ x, ¬ linked x x = true
    decide +kernel⟩

def graph := asGraph raw

theorem link (x y : Point) : graph.Adj x y ↔ linked x y = true := asGraph_adj raw x y

theorem regular : graph.Regular 7 := by
  apply table_regular (asGraph_simple raw) linked link
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem parameters : graph.DegreeDiameter 7 2 := by
  refine ⟨graph.regular_max regular,diameter_two_table linked link ?_⟩
  decide +kernel

theorem maximum : graph.Maximum 7 2 := graph.moore_maximum ⟨parameters,by decide⟩

theorem counts : graph.order = 50 ∧ graph.size = 175 ∧ graph.diameter = 2 := by
  have o : graph.order = 50 := by decide
  have r := graph.handshaking
  simp only [show ∀ x, graph.degree x = 7 from regular,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul] at r
  exact ⟨o,by omega,by simpa using diameter_exact (k := 1) parameters (by decide)⟩

end HoffmanSingleton

theorem maximum_seven_two :
    maximumOrder 7 2 = 50 := HoffmanSingleton.maximum.2.symm.trans HoffmanSingleton.counts.1

end UGraph

end
end Xu
