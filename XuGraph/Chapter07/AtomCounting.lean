import XuGraph.Chapter07.AtomOrbits

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace DGraph
variable {D : DGraph V E} {A B C F₀ T S U : Finset V} [Fintype V]

theorem no_arcs_bound (i : ∀ y ∈ B, y ∉ A) (j : ∀ x ∈ A, ∀ y ∈ B, ¬D.Arc x y) :
    A.card + B.card + (D.fringe A).card ≤ D.order := by
  have b : B ⊆ D.exterior A := fun y v =>
    mem_exterior.mpr ⟨i _ v,fun x u => j x u y v⟩
  have := card_le_card b
  have := D.fringe_card_sum A
  omega

theorem KSides.count_meet (a : D.KSides A B) (b : D.KSides C T) :
    (A ∩ C).card + (B ∪ T).card + (D.fringe (A ∩ C)).card ≤ D.order := by
  apply no_arcs_bound
  · intro y v h
    obtain ⟨i,j⟩ := mem_inter.mp h
    exact (mem_union.mp v).elim (disjoint_left.mp a.disjoint i) (disjoint_left.mp b.disjoint j)
  intro x u y v
  obtain ⟨i,j⟩ := mem_inter.mp u
  exact (mem_union.mp v).elim (a.missing _ i y) (b.missing _ j y)

theorem KSides.figure713 (a : D.KSides A B) (b : D.KSides C T) :
    (D.fringe (A ∩ C)).card + (D.reverse.fringe (B ∩ T)).card ≤ 2*D.vertexConnectivity := by
  have l := a.count_meet b
  have r := a.rev.count_meet b.rev
  rw [show D.reverse.order = D.order from rfl] at r
  have := card_union_add_card_inter A C
  have := card_union_add_card_inter B T
  have := a.size
  have := b.size
  omega

theorem PositiveAtom.proper_subset (a : D.PositiveAtom A) (i : C.Nonempty) (l : C ⊂ A) :
    D.vertexConnectivity < (D.fringe C).card := by
  obtain ⟨⟨B,g⟩,s⟩ := a
  have m : B ⊆ D.exterior C := by
    intro y j
    exact mem_exterior.mpr ⟨fun u => disjoint_left.mp g.disjoint (l.1 u) j,
      fun x u => g.missing x (l.1 u) y j⟩
  have h := exterior_gap i (g.right.mono m)
  have b : C.card + (D.exterior C).card + D.vertexConnectivity ≤ D.order := h.bound
  have t := D.fringe_card_sum C
  by_contra! e
  have v : D.KSides C (D.exterior C) := ⟨h,g.strong,by omega⟩
  exact (card_lt_card l).not_ge (s.le.trans v.left_bound)

end DGraph

end
end Xu
