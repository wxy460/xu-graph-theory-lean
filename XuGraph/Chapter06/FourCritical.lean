import XuGraph.Chapter06.KYCount
import XuGraph.Chapter06.GreedyOrder

namespace Xu.UGraph
open Finset
open scoped Classical
variable {V E : Type*} [Fintype V] [Fintype E] {G : UGraph V E}

theorem KY_pairs (s : G.Simple) :
    #(KY.pairs (G.toSimpleGraph s) univ) = 2 * G.size := by
  rw [KY.deg_sum,← G.handshaking]
  apply sum_congr rfl
  intro x _
  rw [← G.lastSet_card s]
  rfl

theorem Critical.four_edges (h : G.Critical 4) : 5 * G.order ≤ 3 * G.size + 2 := by
  have n : ¬ KY.Paint (G.toSimpleGraph h.simple) univ := by
    rintro ⟨c,p⟩
    exact h.no ⟨c,fun _ _ => p (mem_univ _) (mem_univ _)⟩
  have a := KY.critical n (by
    intro T t
    obtain ⟨c,p⟩ := h.paint (S := ↑T) (fun e => t.2 fun x _ =>
      show x ∈ (↑T : Set V) from e.symm ▸ Set.mem_univ x)
    exact ⟨c,fun _ i _ j => p _ i _ j⟩)
  rw [KY.pot,KY_pairs,card_univ] at a
  unfold order
  omega

end Xu.UGraph
