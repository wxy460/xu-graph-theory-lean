import XuGraph.Chapter05.BondySets

namespace Xu.UGraph
open Set BondyCut
noncomputable section
variable {V E : Type*} {G : UGraph V E} {I : Set V} {x y : V} {A B : Finset V}
variable [Fintype V] [Fintype E] [DecidableEq V]

def DegreeSum (G : UGraph V E) (n : ℕ) :=
  ∀ x y, x ≠ y → ¬G.Adj x y → n ≤ G.degree x + G.degree y

theorem neighborhood_sum (s : G.Simple) (x y : V) :
    (G.neighborsAt x ∪ G.neighborsAt y).ncard +
    (G.neighborsAt x ∩ G.neighborsAt y).ncard = G.degree x + G.degree y := by
  rw [ncard_union_add_ncard_inter,neighborsAt,neighborsAt,adjacent_count s,adjacent_count s]

theorem Independent.common_lower (m : G.Independent I) (s : G.Simple)
    (o : G.DegreeSum G.order) (i : x ∈ I) (j : y ∈ I) (n : x ≠ y) :
    I.ncard ≤ (G.neighborsAt x ∩ G.neighborsAt y).ncard := by
  have h := o x y n (m.onSet _ i _ j)
  have r := neighborhood_sum s x y
  have t := union_indep m i j
  have w := ncard_le_card I
  rw [Nat.card_eq_fintype_card] at w t
  unfold order at h
  omega

theorem Independent.gap_one (m : G.Independent I) (s : G.Simple)
    (o : G.DegreeSum G.order) (g : Chain.Gap G.step A B) (i : x ∈ I) (a : x ∈ A) :
    I.ncard ≤ (rest A B).ncard := by
  by_cases e : ∃ y ∈ B, y ∈ I
  · obtain ⟨y,b,j⟩ := e
    exact (m.common_lower s o i j (diff g a b)).trans (ncard_le_ncard (inside g a b))
  push Not at e
  obtain ⟨z,b⟩ := g.right
  have t := union_opposite m i g a b e
  have r := common m i g a b
  have v := ncard_le_ncard (show I ∩ rest A B ⊆ rest A B from inter_subset_right)
  have q := neighborhood_sum s x z
  have k := o x z (diff g a b) (g.missing _ a _ b)
  rw [Nat.card_eq_fintype_card] at t
  unfold order at k
  omega

theorem Independent.gap (m : G.Independent I) (s : G.Simple)
    (o : G.DegreeSum G.order) (g : Chain.Gap G.step A B) :
    A.card + B.card + I.ncard ≤ Fintype.card V := by
  have h : I.ncard ≤ (rest A B).ncard := by
    by_cases i : I ⊆ rest A B
    · exact ncard_le_ncard i
    obtain ⟨v,t,u⟩ := not_subset.mp i
    rcases (not_not.mp (show ¬ v ∈ ((A : Set V) ∪ (B : Set V))ᶜ from u)) with a|b
    · exact m.gap_one s o g t a
    rw [rest,union_comm]
    exact m.gap_one s o (turn g) t b
  have l := rest_size g.disjoint
  rw [Nat.card_eq_fintype_card] at l
  omega

theorem alpha_bondy (s : G.Simple) (n : 2 ≤ G.order) (o : G.DegreeSum G.order) :
    G.independenceNumber ≤ G.vertexConnectivity := by
  obtain ⟨I,m⟩ := independent_max s.1
  rw [m.number]
  refine (Chain.gap_criterion (R := G.step) ?_).mpr (fun _ _ => m.1.gap s o)
  have a := ncard_le_card I
  rw [Nat.card_eq_fintype_card] at a
  unfold order at n
  by_contra! t
  have b := (alpha_order s.1).mp (by rw [m.number,Nat.card_eq_fintype_card];omega)
  haveI : IsEmpty E := b
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp n
  obtain ⟨x,y,w⟩ := exists_pair_ne V
  have h := o x y w (by rintro ⟨e,_⟩;exact isEmptyElim e)
  simp [order,degree] at h

theorem minDegree_sum (G : UGraph V E) {n : ℕ} (d : n ≤ 2*G.minDegree) :
    G.DegreeSum n := by
  intro x y _ _
  have h : G.minDegree ≤ G.degree x := Finset.inf'_le _ (Finset.mem_univ _)
  have r : G.minDegree ≤ G.degree y := Finset.inf'_le _ (Finset.mem_univ _)
  omega

theorem alpha_dirac (s : G.Simple) (n : 2 ≤ G.order) (d : G.order ≤ 2*G.minDegree) :
    G.independenceNumber ≤ G.vertexConnectivity :=
  alpha_bondy s n (G.minDegree_sum d)

end
end Xu.UGraph
