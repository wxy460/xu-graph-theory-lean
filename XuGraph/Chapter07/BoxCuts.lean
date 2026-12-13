import XuGraph.Chapter07.BoxSymmetric
import XuGraph.Chapter07.LambdaFragments
import XuGraph.Chapter07.PartBoundary

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}
  {u v w : W} {D : DGraph V E} {J : DGraph W F}

namespace Boxes
variable {A B S : Finset (V × W)} {T : Finset V} {U : Finset W}

variable [Fintype V] [Fintype W] [Fintype E] [Fintype F]

def rowCost (J : DGraph W F) [Fintype W] [Fintype F] (A : Finset (V × W)) (x : V) :=
  J.outSize (row A x)

theorem cut_sum (D : DGraph V E) (J : DGraph W F) (A : Finset (V × W)) :
    (D.cartesian J).outSize A =
      (∑ x, rowCost J A x) + ∑ u, rowCost D (flip A) u := by
  simp only [rowCost,DGraph.outSize,ProductEdges,Fintype.sum_sum_type,Fintype.sum_prod_type]
  rw [add_comm,sum_comm (α := E)]
  simp only [DGraph.Leaves,DGraph.tail,DGraph.head,DGraph.cartesian,mem_coe,mem_row,flip_at]

theorem flip_cost (D : DGraph V E) (J : DGraph W F) (A : Finset (V × W)) :
    (J.cartesian D).outSize (flip A) = (D.cartesian J).outSize A := by
  rw [cut_sum,cut_sum,flip_flip,add_comm]

omit [Fintype V] [Fintype W] in
theorem flip_side (A : Finset (V × W)) (a : A.Nonempty) :
    (flip A).Nonempty := by
  obtain ⟨x,i⟩ := a
  exact ⟨_,mem_flip.mpr i⟩

theorem flip_compl [DecidableEq V] [DecidableEq W] (A : Finset (V × W)) :
    flip Aᶜ = (flip A)ᶜ := by ext ⟨x,y⟩; simp

theorem left_cut [Nontrivial V] (D : DGraph V E) (J : DGraph W F) :
    (D.cartesian J).edgeConnectivity ≤ J.order * D.edgeConnectivity := by
  obtain ⟨T,⟨⟨x,i⟩,⟨y,j⟩⟩,e⟩ := D.lambda_exists
  obtain ⟨u⟩ := J.vertices
  let R := {p : V × W | p.1 ∈ T}
  have a := (D.cartesian J).edge_le (S := R) (x := (x,u)) i (y := (y,u)) j
  apply a.trans
  rw [← e]
  simp only [DGraph.outSize,ProductEdges,Fintype.sum_sum_type,Fintype.sum_prod_type,
    DGraph.Leaves,DGraph.tail,DGraph.head,DGraph.cartesian,R,Set.mem_setOf_eq]
  rw [sum_comm]
  simp [DGraph.order]
  rw [← card_univ,← smul_eq_mul,← sum_const]
  apply le_of_eq
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro a _
  split <;> rfl

theorem flip_edge_le [Nontrivial V] (D : DGraph V E) (J : DGraph W F) :
    (J.cartesian D).edgeConnectivity ≤ (D.cartesian J).edgeConnectivity := by
  haveI := J.vertices
  obtain ⟨T,⟨⟨x,i⟩,⟨y,j⟩⟩,e⟩ := (D.cartesian J).lambda_exists
  have h := (J.cartesian D).edge_le (S := ↑(flip T.toFinset))
    (mem_flip.mpr (Set.mem_toFinset.mpr i)) (mt (mem_flip (p := y)).mp
      (mt Set.mem_toFinset.mp j))
  rw [flip_cost,Set.coe_toFinset,e] at h
  exact h

def edgeBound (D : DGraph V E) (J : DGraph W F) [DecidableEq V] [DecidableEq W] :=
  min (min (D.order * J.edgeConnectivity) (J.order * D.edgeConnectivity))
    (min (D.minOut+J.minOut) (D.minIn+J.minIn))

theorem edge_upper [Nontrivial V] [Nontrivial W] [DecidableEq V] [DecidableEq W]
    (D : DGraph V E) (J : DGraph W F) :
    (D.cartesian J).edgeConnectivity ≤ edgeBound D J := by
  have h := (D.cartesian J).edge_minDegree
  rw [box_min] at h
  exact le_min (le_min ((flip_edge_le J D).trans (left_cut J D)) (left_cut D J)) h

end Boxes

end
end Xu
