import XuGraph.Chapter07.BoxBoundary

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}
  {u v w : W} {D : DGraph V E} {J : DGraph W F}

namespace Boxes
variable {A B S : Finset (V × W)} {T : Finset V} {U : Finset W}

open DGraph

theorem allowance [Fintype V] [DecidableEq V] (p : V → ℕ) (R : Finset V)
    (i : x ∈ R) (j : y ∈ R) (d : x ≠ y) (h : ∀ z ∈ R, 1 ≤ p z) :
    R.card + (p x + p y) ≤ (∑ z, p z) + 2 := by
  let Q := (R.erase x).erase y
  have m : y ∈ R.erase x := mem_erase.mpr ⟨d.symm,j⟩
  have l : ∑ z ∈ R, p z ≤ ∑ z, p z :=
    sum_le_sum_of_subset (subset_univ _)
  have z : Q.card ≤ ∑ a ∈ Q, p a := by
    simpa using (card_nsmul_le_sum Q p (1 : ℕ) fun a b => h a
      (mem_of_mem_erase (mem_of_mem_erase b)))
  have a := add_sum_erase R p i
  have b := add_sum_erase (R.erase x) p m
  have g : R.card = Q.card + 2 := by
    have := card_pos.mpr (show (R.erase x).Nonempty from ⟨_,m⟩)
    have j := card_erase_of_mem i
    unfold Q
    rw [card_erase_of_mem m]
    omega
  unfold Q at g z
  omega

variable [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

theorem total_gap (g : Chain.Gap (D.cartesian J).step A B) :
    A.card + B.card + ((A ∪ B)ᶜ).card = Fintype.card (V × W) := by
  have i := card_le_univ (A ∪ B)
  rw [← card_union_of_disjoint g.disjoint,card_compl]
  omega

theorem flip_union (A B : Finset (V × W)) : (flip A ∪ flip B)ᶜ = flip (A ∪ B)ᶜ := by
  ext ⟨u,x⟩
  simp

theorem slice_sum (g : Chain.Gap (D.cartesian J).step A B) (x : V) :
    (row A x).card + (row B x).card + (row (A ∪ B)ᶜ x).card = Fintype.card W := by
  have d : Disjoint (row A x) (row B x) := disjoint_left.mpr fun _ i j =>
    disjoint_left.mp g.disjoint (mem_row.mp i) (mem_row.mp j)
  have h : row (A ∪ B)ᶜ x = (row A x ∪ row B x)ᶜ := by ext; simp
  rw [h,← card_union_of_disjoint d,card_compl]
  have := card_le_univ (row A x ∪ row B x)
  omega

theorem slice_min (g : Chain.Gap (D.cartesian J).step A B)
    (i : x ∈ atFirst A) (j : x ∈ atFirst B) :
    J.vertexConnectivity ≤ (row (A ∪ B)ᶜ x).card := by
  have h := (full_line i j g).bound
  have := slice_sum g x
  unfold vertexConnectivity
  omega

variable [Fintype E] [Fintype F]

omit [Fintype W] [DecidableEq W] [Fintype F] in
theorem out_lt (s : D.Simple) : D.minOut + 1 ≤ Fintype.card V := by
  obtain ⟨x⟩ := D.vertices
  exact (fringe_bound s (singleton_nonempty x)).trans (card_le_univ _)

theorem rectangle (s : D.Simple) (t : J.Simple) (c : D.Strong) (d : J.Strong)
    (a : A.Nonempty) (b : Blocked D J A S)
    (p : ∃ x, x ∉ atFirst A) (q : ∃ u, u ∉ atFirst (flip A)) :
    D.minOut + J.minOut ≤ S.card := by
  obtain ⟨x,i,y,j,e,r⟩ := separate_pair c t b a p
  have w := allowance (fun a => (row S a).card) (atFirst A ∪ D.fringe (atFirst A))
    (mem_union_left _ i) (mem_union_right _ (mem_fringe.mpr ⟨j,x,i,e⟩))
    (D.arc_distinct s e) (fun _ h => support_rows b d q h)
  dsimp only at w
  rw [sum_rows] at w
  have m := fringe_bound s (first_nonempty a)
  omega

theorem rectangle_in (s : D.Simple) (t : J.Simple) (c : D.Strong) (d : J.Strong)
    (g : Chain.Gap (D.cartesian J).step A B)
    (p : ∃ x, x ∉ atFirst B) (q : ∃ u, u ∉ atFirst (flip B)) :
    D.minIn + J.minIn ≤ ((A ∪ B)ᶜ).card := by
  have r := rectangle (D.reverse_simple s) (J.reverse_simple t)
    (reverse_strong.mpr c) (reverse_strong.mpr d) g.right (gap_blocked (reverse_gap g)) p q
  rw [union_comm B A,minOut,minOut,show D.reverse.outDegree = D.inDegree from funext fun t =>
    (D.reverse_degrees t).1,show J.reverse.outDegree = J.inDegree from funext fun t =>
    (J.reverse_degrees t).1] at r
  exact r

end Boxes

end
end Xu
