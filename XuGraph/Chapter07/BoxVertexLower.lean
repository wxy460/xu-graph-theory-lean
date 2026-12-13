import XuGraph.Chapter07.BoxCross

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}
  {u v w : W} {D : DGraph V E} {J : DGraph W F}

namespace Boxes
variable {A B S : Finset (V × W)} {T : Finset V} {U : Finset W}

variable [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] [Fintype E] [Fintype F]

def vertexBound (D : DGraph V E) (J : DGraph W F) : ℕ :=
  min (min (D.order * J.vertexConnectivity) (J.order * D.vertexConnectivity))
    (min (D.minOut + J.minOut) (D.minIn + J.minIn))

theorem gap_size (s : D.Simple) (t : J.Simple) (c : D.Strong) (d : J.Strong)
    (g : Chain.Gap (D.cartesian J).step A B) :
    vertexBound D J ≤ ((A ∪ B)ᶜ).card := by
  have low₁ : vertexBound D J ≤ Fintype.card V * J.vertexConnectivity :=
    (min_le_left _ _).trans (min_le_left _ _)
  have low₂ : vertexBound D J ≤ Fintype.card W * D.vertexConnectivity :=
    (min_le_left _ _).trans (min_le_right _ _)
  have out : vertexBound D J ≤ D.minOut + J.minOut :=
    (min_le_right _ _).trans (min_le_left _ _)
  have inn : vertexBound D J ≤ D.minIn + J.minIn :=
    (min_le_right _ _).trans (min_le_right _ _)
  by_contra! r
  have l := r.trans_le low₁
  have h := r.trans_le low₂
  have a : (∀ x, x ∈ atFirst A) ∨ (∀ u, u ∈ atFirst (flip A)) := by
    by_contra! k
    exact r.not_ge (out.trans (rectangle s t c d g.left (gap_blocked g) k.1 k.2))
  have b : (∀ x, x ∈ atFirst B) ∨ (∀ u, u ∈ atFirst (flip B)) := by
    by_contra! k
    exact r.not_ge (inn.trans (rectangle_in s t c d g k.1 k.2))
  have far : ((A ∪ B)ᶜ).card + 1 < Fintype.card V + Fintype.card W := by
    have i := out_lt s
    have j := out_lt t
    omega
  rcases a with i|i <;> rcases b with j|j
  · exact l.not_ge (same_rows g i j)
  · exact far.not_ge (crossed g i j l h)
  · apply far.not_ge
    rw [union_comm A B]
    apply crossed (reverse_gap g) j i
    · rw [DGraph.reverse_vertex,union_comm]
      exact l
    · rw [DGraph.reverse_vertex,union_comm]
      exact h
  · have p := same_rows (flip_gap g) i j
    rw [flip_union,card_flip] at p
    exact h.not_ge p

omit [DecidableEq V] [DecidableEq W] [Fintype E] [Fintype F] in
theorem separate_sum (D : DGraph V E) (J : DGraph W F)
    (p : V → ℕ) (q : W → ℕ) (f : V × W → ℕ) (h : ∀ x y, f (x,y) = p x + q y) :
    minValue (D.cartesian J).vertices f = minValue D.vertices p + minValue J.vertices q := by
  haveI := D.vertices
  haveI := J.vertices
  unfold minValue
  apply le_antisymm
  · obtain ⟨x,_,i⟩ := exists_mem_eq_inf' univ_nonempty p
    obtain ⟨y,_,j⟩ := exists_mem_eq_inf' univ_nonempty q
    rw [i,j,← h]
    exact inf'_le _ (mem_univ _)
  apply le_inf'
  rintro ⟨x,y⟩ _
  rw [h]
  exact Nat.add_le_add (inf'_le _ (mem_univ x)) (inf'_le _ (mem_univ y))

theorem box_min (D : DGraph V E) (J : DGraph W F) :
    (D.cartesian J).minDegree = min (D.minOut+J.minOut) (D.minIn+J.minIn) := by
  rw [DGraph.minDegree]
  exact congrArg₂ min
    (separate_sum D J D.outDegree J.outDegree _ (fun x y => (D.cartesian_degrees J x y).1))
    (separate_sum D J D.inDegree J.inDegree _ (fun x y => (D.cartesian_degrees J x y).2))

theorem vertex_lower (s : D.Simple) (t : J.Simple) (c : D.Strong) (d : J.Strong) :
    vertexBound D J ≤ (D.cartesian J).vertexConnectivity := by
  have h := (D.cartesian J).simple_min_le (simple s t)
  rw [box_min] at h
  apply (Chain.gap_criterion ((min_le_right _ _).trans h)).mpr
  intro A B g
  have := total_gap (D := D) (J := J) g
  have := gap_size s t c d g
  change A.card + B.card + vertexBound D J ≤ _
  omega

end Boxes

end
end Xu
