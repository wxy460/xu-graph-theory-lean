import XuGraph.Chapter07.BoxVertex

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}
  {u v w : W} {D : DGraph V E} {J : DGraph W F}

namespace Boxes
variable {A B S : Finset (V × W)} {T : Finset V} {U : Finset W}

variable [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

theorem one_per (c : D.Strong) (g : Chain.Gap (D.cartesian J).step A B)
    (p : ∃ x, x ∉ atFirst A) (i : u ∈ atFirst (flip A)) :
    1 ≤ (row (flip (A ∪ B)ᶜ) u).card := by
  rw [← flip_union]
  exact support_rows (gap_blocked (flip_gap g)) c (by rwa [flip_flip]) (mem_union_left _ i)

theorem shared (g : Chain.Gap (D.cartesian J).step A B)
    (i : u ∈ atFirst (flip A)) (j : u ∈ atFirst (flip B)) :
    D.vertexConnectivity ≤ (row (flip (A ∪ B)ᶜ) u).card := by
  rw [← flip_union]
  exact slice_min (flip_gap g) i j

theorem count_layers (g : Chain.Gap (D.cartesian J).step A B)
    (i : ∀ u, u ∈ atFirst (flip A)) (j : ∀ u, u ∈ atFirst (flip B)) :
    ((A ∪ B)ᶜ).card = ∑ u, (row (flip (A ∪ B)ᶜ) u).card ∧
    J.order * D.vertexConnectivity ≤ ((A ∪ B)ᶜ).card := by
  have t := same_rows (flip_gap g) i j
  rw [flip_union,card_flip] at t
  exact ⟨by rw [sum_rows,card_flip],t⟩

end Boxes

end
end Xu
