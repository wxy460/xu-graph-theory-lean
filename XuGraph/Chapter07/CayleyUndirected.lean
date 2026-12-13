import XuGraph.Chapter07.SwapSign

namespace Xu
open Finset
open scoped Classical
noncomputable section

namespace Cayley

variable {Γ : Type*} [Group Γ] {S : Finset Γ}

theorem network_connected [Finite Γ] (h : 1 ∉ S) (e : invSet S = S) :
    (undirected S h e).Connected ↔ Generates S := by
  rw [← strong_iff]
  have r : (undirected S h e).Adj = (digraph S).Arc :=
    funext fun _ => funext fun _ => propext (UGraph.asGraph_adj _ _ _)
  unfold UGraph.Connected DGraph.Strong DGraph.Reaches
  rw [r]

theorem network_reg [Fintype Γ] [DecidableEq Γ] (h : 1 ∉ S) (e : invSet S = S) :
    (undirected S h e).Regular S.card := by
  intro x
  rw [← (undirected S h e).lastSet_card (UGraph.asGraph_simple _)]
  refine card_bij (fun y _ => x⁻¹*y) ?_ ?_ ?_
  · intro y i
    exact (adj h e x y).mp (mem_filter.mp i).2
  · exact fun y _ z _ r => mul_left_cancel r
  intro p i
  exact ⟨x*p,mem_filter.mpr ⟨mem_univ _,(adj h e _ _).mpr (by simpa)⟩,inv_mul_cancel_left _ _⟩

theorem inverse_closed (t : ∀ p ∈ S, p⁻¹ ∈ S) : invSet S = S := by
  ext p
  rw [mem_invSet]
  exact ⟨fun i => inv_inv p ▸ t _ i,t _⟩

end Cayley

end
end Xu
