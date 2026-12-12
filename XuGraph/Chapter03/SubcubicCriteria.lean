import XuGraph.Chapter03.OuterObstructions
import XuGraph.Chapter03.Uncontract
import XuGraph.Chapter01.LineGraph

namespace Xu.UGraph
open Finset
variable {V E : Type*} {G : UGraph V E}

theorem subcubic_iff [Fintype E] [DecidableEq V] (l : ∀ e, ¬G.Loop e) :
    G.Subcubic ↔ ∀ x, G.degree x ≤ 3 := by
  classical
  have eq (x : V) : 3 < G.degree x ↔ ∃ a b c d, G.Inc a x ∧ G.Inc b x ∧ G.Inc c x ∧ G.Inc d x ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    rw [← G.incident_card l,three_lt_card_iff]
    simp [incidentEdges]
  simp_rw [← not_lt,eq]
  unfold Subcubic
  push Not
  simp only [ne_eq,or_iff_not_imp_left]

theorem k4_subcubic : Kfour.Subcubic := by
  apply (subcubic_iff Grid.k4_complete.1.1).mpr
  intro x
  rw [Kfour.complete_degree Grid.k4_complete x]
  decide

theorem k23_subcubic : KtwoThree.Subcubic := by
  apply (subcubic_iff k23_simple.1).mpr
  decide +kernel

theorem k33_subcubic : (biclique (Fin 3)).Subcubic := by
  apply (subcubic_iff (biclique_simple _).1).mpr
  intro x
  rw [biclique_regular _ x]
  decide

theorem outer_forbidden_iff (G : UGraph V E) : G.NoOuterMinor ↔ G.NoOuterSubdivision := by
  rw [NoOuterMinor,NoOuterSubdivision,subcubic_minor_iff Grid.k4_complete.1 k4_subcubic,
    subcubic_minor_iff k23_simple k23_subcubic]

theorem kuratowski_wagner_diff (G : UGraph V E) :
    G.NoKuratowski ↔ ¬G.ContainsSubdivision (Grid.graph Grid.k5E) ∧
      ¬G.ContainsMinor (biclique (Fin 3)) := by
  rw [NoKuratowski,subcubic_minor_iff (biclique_simple _) k33_subcubic]

theorem chartrand_of_wagner [Finite V] [Finite E] (h : G.apex.Wagner) : G.ChartrandHarary :=
  (outer_minor_of_wagner h).trans (outer_forbidden_iff _)

theorem chartrand_four [Fintype V] [Fintype E] (k : G.order ≤ 4) : G.ChartrandHarary :=
  chartrand_of_wagner (wagner_five (by rw [apex_order];omega))

end Xu.UGraph
