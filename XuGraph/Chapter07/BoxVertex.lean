import XuGraph.Chapter07.BoxVertexLower

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}
  {u v w : W} {D : DGraph V E} {J : DGraph W F}

namespace Boxes
variable {A B S : Finset (V × W)} {T : Finset V} {U : Finset W}

variable [Fintype V] [Fintype W]

theorem flip_le (D : DGraph V E) (J : DGraph W F) :
    (D.cartesian J).vertexConnectivity ≤ (J.cartesian D).vertexConnectivity := by
  have b := Chain.connectivity_bound (D.cartesian J).step
  rw [Fintype.card_prod,Nat.mul_comm,← Fintype.card_prod] at b
  apply (Chain.gap_criterion b).mpr
  intro A B g
  have h := (flip_gap (D := J) (J := D) g).bound
  rw [card_flip,card_flip,Fintype.card_prod,Nat.mul_comm,← Fintype.card_prod] at h
  exact h

theorem vertex_comm (D : DGraph V E) (J : DGraph W F) :
    (D.cartesian J).vertexConnectivity = (J.cartesian D).vertexConnectivity :=
  le_antisymm (flip_le D J) (flip_le J D)

omit [Fintype V] in
theorem product_gap {R : Finset V} (a : Chain.Gap D.step T R) (J : DGraph W F) :
    Chain.Gap (D.cartesian J).step (T ×ˢ univ) (R ×ˢ univ) := by
  haveI := J.vertices
  refine ⟨a.left.product univ_nonempty,a.right.product univ_nonempty,?_,?_⟩
  · exact disjoint_left.mpr fun _ i j =>
      disjoint_left.mp a.disjoint (mem_product.mp i).1 (mem_product.mp j).1
  intro x i y j t
  have u := (mem_product.mp i).1
  have v := (mem_product.mp j).1
  exact ((D.cartesian_arc J _ _).mp t).elim (fun z => a.missing _ u _ v z.1)
    (fun z => disjoint_left.mp a.disjoint (z.1 ▸ u) v)

theorem span_separator (q : ∃ x y, x ≠ y ∧ ¬ D.Arc x y) (J : DGraph W F) :
    (D.cartesian J).vertexConnectivity ≤ J.order * D.vertexConnectivity := by
  obtain ⟨S,r,s⟩ := Chain.connectivity_noncomplete (R := D.step) q
  obtain ⟨A,B,g,l⟩ := r.gap
  have h := (product_gap g J).bound
  rw [card_product,card_product,card_univ,Fintype.card_prod,← l,
    Nat.add_mul,Nat.add_mul] at h
  change Chain.connectivity (D.cartesian J).step ≤ Fintype.card W * Chain.connectivity D.step
  rw [← s,Nat.mul_comm]
  omega

variable [DecidableEq V] [DecidableEq W] [Fintype E] [Fintype F]

theorem first_bound [Nontrivial V] (s : D.Simple) (t : J.Simple) :
    (D.cartesian J).vertexConnectivity ≤ J.order * D.vertexConnectivity := by
  by_cases q : ∃ x y, x ≠ y ∧ ¬D.Arc x y
  · exact span_separator q J
  push Not at q
  have i := (D.cartesian J).vertex_edge.trans (D.cartesian J).edge_minDegree
  rw [box_min] at i
  refine (i.trans (min_le_left _ _)).trans ?_
  have r := out_lt s
  have u := out_lt t
  rw [D.vertex_complete q,DGraph.order,DGraph.order]
  have a : 1 < Fintype.card V := Fintype.one_lt_card
  have b := Nat.mul_le_mul_left (Fintype.card W - 1) (show 1 ≤ Fintype.card V - 1 by omega)
  rw [Nat.mul_one,Nat.sub_mul,Nat.one_mul] at b
  have v : Fintype.card V - 1 ≤ Fintype.card W * (Fintype.card V - 1) :=
    Nat.le_mul_of_pos_left _ (by omega)
  omega

theorem vertex_upper [Nontrivial V] [Nontrivial W] (s : D.Simple) (t : J.Simple) :
    (D.cartesian J).vertexConnectivity ≤ vertexBound D J := by
  have h := (D.cartesian J).vertex_edge.trans (D.cartesian J).edge_minDegree
  rw [box_min] at h
  refine le_min (le_min ?_ (first_bound s t)) h
  rw [vertex_comm]
  exact first_bound t s

theorem directed_vertex [Nontrivial V] [Nontrivial W]
    (s : D.Simple) (t : J.Simple) (c : D.Strong) (d : J.Strong) :
    (D.cartesian J).vertexConnectivity =
      min (min (D.order * J.vertexConnectivity) (J.order * D.vertexConnectivity))
        (min (D.minOut+J.minOut) (D.minIn+J.minIn)) :=
  le_antisymm (vertex_upper s t) (vertex_lower s t c d)

end Boxes

end
end Xu
