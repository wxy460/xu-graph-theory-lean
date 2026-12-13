import XuGraph.Chapter07.FragmentSides

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace DGraph
variable {D : DGraph V E} {A B C F₀ T S U : Finset V} [Fintype V]

theorem KSides.meet_gap (a : D.KSides A B) (b : D.KSides C T) (i : (A ∩ C).Nonempty) :
    Chain.Gap D.step (A ∩ C) (B ∪ T) := by
  refine ⟨i,a.right.mono subset_union_left,disjoint_left.mpr ?_,?_⟩
  · intro x u v
    obtain ⟨j,k⟩ := mem_inter.mp u
    exact (mem_union.mp v).elim (disjoint_left.mp a.disjoint j) (disjoint_left.mp b.disjoint k)
  intro x u y v
  obtain ⟨j,k⟩ := mem_inter.mp u
  exact (mem_union.mp v).elim (a.missing x j y) (b.missing x k y)

theorem KSides.intersects (a : D.KSides A B) (b : D.KSides C T)
    (l : A.card ≤ T.card) (i : (A ∩ C).Nonempty) : (B ∩ T).Nonempty := by
  have g := (a.meet_gap b i).bound
  change _ + _ + D.vertexConnectivity ≤ D.order at g
  have := card_union_add_card_inter B T
  have := a.size
  have := card_pos.mpr i
  exact card_pos.mp (by omega)

theorem KSides.uncross (a : D.KSides A B) (b : D.KSides C T)
    (i : (A ∩ C).Nonempty) (j : (B ∩ T).Nonempty) :
    D.KSides (A ∩ C) (B ∪ T) ∧ D.KSides (A ∪ C) (B ∩ T) := by
  have g := a.meet_gap b i
  have h := gap_reverse (D := D.reverse) (a.rev.meet_gap b.rev j)
  have p : (A ∩ C).card + (B ∪ T).card + D.vertexConnectivity ≤ D.order := g.bound
  have q : (A ∪ C).card + (B ∩ T).card + D.vertexConnectivity ≤ D.order := h.bound
  have := card_union_add_card_inter A C
  have := card_union_add_card_inter B T
  have := a.size
  have := b.size
  exact ⟨⟨g,a.strong,by omega⟩,⟨h,a.strong,by omega⟩⟩

theorem PositiveAtom.meet (a : D.PositiveAtom A) (c : D.PositiveFragment C) :
    (A ∩ C).Nonempty ↔ A ⊆ C := by
  obtain ⟨⟨B,g⟩,s⟩ := a
  obtain ⟨T,h⟩ := c
  refine ⟨fun i => ?_,fun sub => g.left.mono (subset_inter_iff.mpr ⟨Subset.rfl,sub⟩)⟩
  have j := g.intersects h (s.le.trans h.right_bound) i
  have e := eq_of_subset_of_card_le (inter_subset_left (s₁ := A) (s₂ := C))
    (s.le.trans (g.uncross h i j).1.left_bound)
  exact inter_eq_left.mp e

theorem NegativeAtom.meet (a : D.NegativeAtom A) (c : D.NegativeFragment C) :
    (A ∩ C).Nonempty ↔ A ⊆ C :=
  (reverse_atom.mpr a).meet (reverse_positive.mpr c)

theorem PositiveAtom.disjoint (a : D.PositiveAtom A) (c : D.PositiveAtom C) (e : A ≠ C) :
    Disjoint A C :=
  disjoint_left.mpr fun x i j => e (eq_of_subset_of_card_le
    ((a.meet c.1).mp ⟨x,mem_inter.mpr ⟨i,j⟩⟩) (c.2.trans a.2.symm).le)

theorem NegativeAtom.disjoint (a : D.NegativeAtom A) (c : D.NegativeAtom C) (e : A ≠ C) :
    Disjoint A C :=
  (reverse_atom.mpr a).disjoint (reverse_atom.mpr c) e

theorem PositiveAtom.separation (a : D.PositiveAtom A) (i : x ∈ A) (j : y ∈ A)
    (s : Chain.Separator D.step x y S) : D.vertexConnectivity + 1 ≤ S.card := by
  have b : D.vertexConnectivity ≤ S.card := Chain.Disconnects.bound ⟨x,y,s⟩
  by_contra! l
  have h := a.1.choose_spec.strong
  obtain ⟨C,T,g,u,v,_⟩ := separator_sides s h (by omega)
  have m := (a.meet ⟨T,g⟩).mp ⟨_,mem_inter.mpr ⟨i,u⟩⟩
  exact disjoint_left.mp g.disjoint (m j) v

theorem PositiveAtom.local_bound [Fintype E] (a : D.PositiveAtom A)
    (i : x ∈ A) (j : y ∈ A) (d : x ≠ y) (n : ¬D.Arc x y) :
    D.vertexConnectivity + 1 ≤ Chain.zeta D.step x y := by
  obtain ⟨S,m,u⟩ := Chain.min_separator (R := D.step)
    (Chain.separator_exists d (fun e t => n ⟨e,t⟩))
  rw [D.vertex_menger d n,← u]
  exact a.separation i j m.1

end DGraph

end
end Xu
