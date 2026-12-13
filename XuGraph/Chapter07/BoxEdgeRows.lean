import XuGraph.Chapter07.BoxCuts

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}
  {u v w : W} {D : DGraph V E} {J : DGraph W F}

namespace Boxes
variable {A B S : Finset (V × W)} {T : Finset V} {U : Finset W}

variable [Fintype W] [Fintype F]

theorem boundary_le (J : DGraph W F) (U : Finset W) : (J.fringe U).card ≤ J.outSize U := by
  let R := univ.filter (fun f => J.Leaves U f)
  have a : J.fringe U ⊆ R.image J.head := by
    intro u i
    obtain ⟨n,v,j,f,r⟩ := DGraph.mem_fringe.mp i
    exact mem_image.mpr ⟨f,mem_filter.mpr ⟨mem_univ _,by
      simp [DGraph.Leaves,DGraph.tail,DGraph.head,r,j,n]⟩,
      congrArg Prod.snd r⟩
  rw [DGraph.outSize,← card_filter]
  exact (card_le_card a).trans card_image_le

theorem row_positive (c : J.Strong) (p : ∃ u, u ∉ atFirst (flip A)) (i : x ∈ atFirst A) :
    1 ≤ rowCost J A x := by
  obtain ⟨u,m⟩ := p
  exact (fringe_positive c (first_iff.mp i) ⟨u,fun j => m (row_subset A x j)⟩).trans
    (boundary_le J _)

theorem row_min [Fintype V] [DecidableEq V] [DecidableEq W] (J : DGraph W F) (x : V)
    (i : x ∈ atFirst A) (j : x ∈ atFirst Aᶜ) :
    J.edgeConnectivity ≤ rowCost J A x := by
  obtain ⟨u,p⟩ := first_iff.mp i
  obtain ⟨v,q⟩ := mem_first.mp j
  exact J.edge_le (S := ↑(row A x)) p (y := v) (fun h => mem_compl.mp q (mem_row.mp h))

variable [Fintype V] [DecidableEq V] [DecidableEq W]

theorem all_rows (J : DGraph W F) (i : ∀ x, x ∈ atFirst A) (j : ∀ x, x ∈ atFirst Aᶜ) :
    Fintype.card V * J.edgeConnectivity ≤ ∑ x, rowCost J A x := by
  simpa using card_nsmul_le_sum univ (rowCost J A) J.edgeConnectivity
    (fun x _ => row_min J _ (i x) (j x))

theorem many_rows (s : J.Simple) (c : J.Strong) (p : ∃ u, u ∉ atFirst (flip A))
    (a : A.Nonempty) : (atFirst A).card + J.minOut ≤
      (∑ x, rowCost J A x) + (atFirst (flip A)).card := by
  obtain ⟨x,i⟩ := first_nonempty a
  have e := fringe_bound s (first_iff.mp i)
  rw [card_union_of_disjoint (J.fringe_disjoint _)] at e
  have k : (J.fringe (row A x)).card ≤ rowCost J A x := boundary_le _ _
  have r := card_le_card (row_subset A x)
  have t : ((atFirst A).erase x).card ≤ ∑ y ∈ (atFirst A).erase x, rowCost J A y := by
    simpa using card_nsmul_le_sum ((atFirst A).erase x) (rowCost J A) (1 : ℕ)
      (fun _ h => row_positive c p (mem_of_mem_erase h))
  have g : ∑ y ∈ atFirst A, rowCost J A y ≤ ∑ y, rowCost J A y :=
    sum_le_sum_of_subset (subset_univ _)
  have l := add_sum_erase (atFirst A) (rowCost J A) i
  rw [card_erase_of_mem i] at t
  omega

variable [Fintype E]

theorem box_out (s : D.Simple) (t : J.Simple) (c : D.Strong) (d : J.Strong)
    (a : A.Nonempty) (p : ∃ x, x ∉ atFirst A) (q : ∃ u, u ∉ atFirst (flip A)) :
    D.minOut + J.minOut ≤ (D.cartesian J).outSize A := by
  have i := many_rows t d q a
  have j := many_rows s c (A := flip A) (by rwa [flip_flip]) (flip_side A a)
  rw [flip_flip] at j
  rw [cut_sum]
  omega

theorem box_in (s : D.Simple) (t : J.Simple) (c : D.Strong) (d : J.Strong)
    (a : (Aᶜ).Nonempty) (p : ∃ x, x ∉ atFirst Aᶜ) (q : ∃ u, u ∉ atFirst (flip Aᶜ)) :
    D.minIn + J.minIn ≤ (D.cartesian J).outSize A := by
  have h := box_out (D.reverse_simple s) (J.reverse_simple t)
    (DGraph.reverse_strong.mpr c) (DGraph.reverse_strong.mpr d) a p q
  rw [← reverse_box,DGraph.reverse_out,coe_compl,DGraph.complement_in,
    DGraph.minOut,DGraph.minOut,
    show D.reverse.outDegree = D.inDegree from funext fun x => (D.reverse_degrees x).1,
    show J.reverse.outDegree = J.inDegree from funext fun u => (J.reverse_degrees u).1] at h
  exact h

end Boxes

end
end Xu
