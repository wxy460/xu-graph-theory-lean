import XuGraph.Chapter01.MooreWitnesses
import XuGraph.Chapter01.MooreDefectTrace

namespace Xu
open Finset Matrix
open scoped Classical
noncomputable section
namespace UGraph

namespace Figure164B

abbrev Point := Fin 15

def rows (x : Point) : ℕ :=
  ([1298, 2085, 4234, 8724, 16457,
    1602, 2224, 4420, 8833, 16680,
    12321, 24642, 17540, 3336, 6672] : List ℕ).get x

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

theorem regular : graph.Regular 4 := by
  apply table_regular (asGraph_simple raw) linked link
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem parameters : graph.DegreeDiameter 4 2 := by
  refine ⟨graph.regular_max regular,diameter_two_table linked link ?_⟩
  decide +kernel

theorem maximum : graph.Maximum 4 2 := maximum_witness graph parameters bound_four_two

theorem counts : graph.order = 15 ∧ graph.size = 30 ∧ graph.diameter = 2 := by
  have o : graph.order = 15 := by decide
  have r := graph.handshaking
  simp only [show ∀ x, graph.degree x = 4 from regular,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul] at r
  exact ⟨o,by omega,by simpa using diameter_exact (k := 1) parameters (by decide)⟩

end Figure164B

theorem maximum_four_two :
    maximumOrder 4 2 = 15 := Figure164B.maximum.2.symm.trans Figure164B.counts.1

end UGraph

end
end Xu
