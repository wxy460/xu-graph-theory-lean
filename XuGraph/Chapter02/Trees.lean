import Mathlib.Combinatorics.SimpleGraph.Acyclic
import XuGraph.Chapter01.Graphs

namespace Xu

variable {V E : Type*}

namespace UGraph

def Forest (G : UGraph V E) : Prop := ∃ h : G.Simple, (G.toSimpleGraph h).IsAcyclic

def Tree (G : UGraph V E) : Prop := ∃ h : G.Simple, (G.toSimpleGraph h).IsTree

end UGraph

namespace Simple

variable (G : SimpleGraph V)

def SpanningTree (T : SimpleGraph V) := T ≤ G ∧ T.IsTree

theorem unique_path :
    G.IsTree ↔ Nonempty V ∧ ∀ x y, ∃! p : G.Walk x y, p.IsPath :=
  SimpleGraph.isTree_iff_existsUnique_path

theorem tree_count [Fintype V] [DecidableRel G.Adj] :
    G.IsTree ↔ G.Connected ∧ G.edgeFinset.card + 1 = Fintype.card V := by
  rw [SimpleGraph.isTree_iff_connected_and_card, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, G.card_edgeSet]

theorem spanning_iff_connected : (∃ T, SpanningTree G T) ↔ G.Connected := by
  constructor
  · rintro ⟨T, h, ht⟩
    exact ht.connected.mono h
  · exact fun h => h.exists_isTree_le

end Simple

end Xu
