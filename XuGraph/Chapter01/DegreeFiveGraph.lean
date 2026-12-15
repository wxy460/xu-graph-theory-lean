import XuGraph.Chapter01.MooreWitnesses

namespace Xu
open Finset Matrix
open scoped Classical
noncomputable section
namespace UGraph

namespace DegreeFiveGraph

abbrev Point := Fin 24

def rows (x : Point) : ℕ :=
  ([488, 468, 3618, 3601, 28682,
    28677, 4751363, 9502723, 2490371, 4521996,
    9043980, 3178508, 2687024, 5374000, 8683568,
    215104, 168576, 107776, 1590016, 1315904,
    796800, 12589312, 10494528, 6308992] : List ℕ).get x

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

theorem regular : graph.Regular 5 := by
  apply table_regular (asGraph_simple raw) linked link
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem parameters : graph.DegreeDiameter 5 2 := by
  refine ⟨graph.regular_max regular,diameter_two_table linked link ?_⟩
  decide +kernel

theorem maximum : graph.Maximum 5 2 := maximum_witness graph parameters bound_five_two

theorem counts : graph.order = 24 ∧ graph.size = 60 ∧ graph.diameter = 2 := by
  have o : graph.order = 24 := by decide
  have r := graph.handshaking
  simp only [show ∀ x, graph.degree x = 5 from regular,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul] at r
  exact ⟨o,by omega,by simpa using diameter_exact (k := 1) parameters (by decide)⟩

end DegreeFiveGraph

theorem maximum_five_two :
    maximumOrder 5 2 = 24 := DegreeFiveGraph.maximum.2.symm.trans DegreeFiveGraph.counts.1

end UGraph

end
end Xu
