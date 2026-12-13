import XuGraph.Chapter07.BoxEdgeRows

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}
  {u v w : W} {D : DGraph V E} {J : DGraph W F}

namespace Boxes
variable {A B S : Finset (V × W)} {T : Finset V} {U : Finset W}

variable [Fintype V] [Fintype W] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq W]

theorem cost_min (s : D.Simple) (t : J.Simple) (c : D.Strong) (d : J.Strong)
    (a : A.Nonempty) (b : (Aᶜ).Nonempty) :
    edgeBound D J ≤ (D.cartesian J).outSize A := by
  have low₁ : edgeBound D J ≤ Fintype.card V * J.edgeConnectivity :=
    (min_le_left _ _).trans (min_le_left _ _)
  have low₂ : edgeBound D J ≤ Fintype.card W * D.edgeConnectivity :=
    (min_le_left _ _).trans (min_le_right _ _)
  have out : edgeBound D J ≤ D.minOut + J.minOut :=
    (min_le_right _ _).trans (min_le_left _ _)
  have inn : edgeBound D J ≤ D.minIn + J.minIn :=
    (min_le_right _ _).trans (min_le_right _ _)
  by_cases i : (∀ x, x ∈ atFirst A) ∧ (∀ x, x ∈ atFirst Aᶜ)
  · rw [cut_sum]
    exact low₁.trans ((all_rows J i.1 i.2).trans (Nat.le_add_right _ _))
  by_cases j : (∀ u, u ∈ atFirst (flip A)) ∧ (∀ u, u ∈ atFirst (flip A)ᶜ)
  · rw [cut_sum]
    exact low₂.trans ((all_rows D j.1 j.2).trans (Nat.le_add_left _ _))
  rw [← flip_compl] at j
  rw [not_and_or,not_forall,not_forall] at i j
  rcases i with ⟨x,m⟩|⟨x,m⟩ <;> rcases j with ⟨u,n⟩|⟨u,n⟩
  · exact out.trans (box_out s t c d a ⟨_,m⟩ ⟨_,n⟩)
  · exact (n (second_mem (mem_compl.mpr fun k => m (first_mem k)))).elim
  · exact (m (first_mem (mem_compl.mpr fun k => n (second_mem k)))).elim
  exact inn.trans (box_in s t c d b ⟨_,m⟩ ⟨_,n⟩)

theorem edge_lower [Nontrivial V] (s : D.Simple) (t : J.Simple) (c : D.Strong) (d : J.Strong) :
    edgeBound D J ≤ (D.cartesian J).edgeConnectivity := by
  haveI := J.vertices
  apply (D.cartesian J).k_edge_iff.mpr
  intro T i j
  have p := cost_min (A := T.toFinset) s t c d (by simpa)
    (by rw [← coe_nonempty,coe_compl,Set.coe_toFinset]; exact j)
  rwa [Set.coe_toFinset] at p

theorem directed_edge [Nontrivial V] [Nontrivial W]
    (s : D.Simple) (t : J.Simple) (c : D.Strong) (d : J.Strong) :
    (D.cartesian J).edgeConnectivity =
      min (min (D.order * J.edgeConnectivity) (J.order * D.edgeConnectivity))
        (min (D.minOut+J.minOut) (D.minIn+J.minIn)) :=
  le_antisymm (edge_upper D J) (edge_lower s t c d)

theorem edge [Nontrivial V] [Nontrivial W] (s : G.Simple) (t : H.Simple)
    (c : G.Connected) (d : H.Connected) :
    (G.cartesian H).edgeConnectivity = min (G.minDegree+H.minDegree)
      (min (G.order * H.edgeConnectivity) (H.order * G.edgeConnectivity)) := by
  rw [← UGraph.symmetric_edge,
    same_edge ((G.cartesian H).symmetric_simple (s.cartesian t))
      (simple (G.symmetric_simple s) (H.symmetric_simple t)) (bidirected G H),
    directed_edge (G.symmetric_simple s) (H.symmetric_simple t)
      (G.symmetric_strong.mpr c) (H.symmetric_strong.mpr d),G.symmetric_edge,H.symmetric_edge,
    (equal_min G).1,(equal_min G).2,(equal_min H).1,(equal_min H).2,min_self,min_comm]
  rfl

end Boxes

end
end Xu
