import XuGraph.Chapter01.MooreWitnesses
import XuGraph.Chapter01.MooreThreeTrace

namespace Xu
open Finset Matrix
open scoped Classical
noncomputable section
namespace UGraph

namespace Figure164A

abbrev Point := Fin 20

def rows (x : Point) : ℕ :=
  ([50, 69, 138, 276, 521,
    264193, 9218, 36868, 147464, 589840,
    655424, 20512, 526464, 81984, 10496,
    327808, 41472, 263424, 163872, 5632] : List ℕ).get x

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

theorem regular : graph.Regular 3 := by
  apply table_regular (asGraph_simple raw) linked link
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem parameters : graph.DegreeDiameter 3 3 := by
  refine ⟨graph.regular_max regular,diameter_three_table linked link ?_⟩
  decide +kernel

theorem maximum : graph.Maximum 3 3 := maximum_witness graph parameters bound_three_three

theorem counts : graph.order = 20 ∧ graph.size = 30 ∧ graph.diameter = 3 := by
  have o : graph.order = 20 := by decide
  have r := graph.handshaking
  simp only [show ∀ x, graph.degree x = 3 from regular,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul] at r
  exact ⟨o,by omega,by simpa using diameter_exact (k := 2) parameters (by decide)⟩

end Figure164A

theorem maximum_three_three :
    maximumOrder 3 3 = 20 := Figure164A.maximum.2.symm.trans Figure164A.counts.1

end UGraph

end
end Xu
