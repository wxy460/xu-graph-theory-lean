import XuGraph.Chapter07.AtomIntersection
import XuGraph.Chapter01.TournamentDeletion

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace DGraph
variable {D : DGraph V E} {A B C F₀ T S U : Finset V} [Fintype V]

omit [Fintype V] in
theorem induce_strong_iff (h : (A : Set V).Nonempty) :
    (D.induce h).Strong ↔ ∀ C : Finset V, C.Nonempty → C ⊂ A →
      ∃ x ∈ C, ∃ y ∈ A \ C, D.Arc x y := by
  rw [strong_iff_cut]
  constructor
  · intro k C m l
    obtain ⟨x,i⟩ := m
    obtain ⟨y,j,v⟩ := exists_of_ssubset l
    let W : Set (A : Set V) := {z | z.val ∈ C}
    obtain ⟨e,u,t⟩ := k W ⟨⟨x,l.1 i⟩,i⟩ ⟨⟨y,j⟩,v⟩
    exact ⟨_,u,_,mem_sdiff.mpr ⟨((D.induce h).head e).property,t⟩,(D.induce_arc h
      ((D.induce h).tail e) ((D.induce h).head e)).mp ⟨e,rfl⟩⟩
  rintro k W ⟨x,i⟩ ⟨y,j⟩
  let C := A.filter fun z => ∃ t : (A : Set V), t.val = z ∧ t ∈ W
  have l : C ⊂ A := ⟨filter_subset _ _,fun b => by
    obtain ⟨t,e,m⟩ := (mem_filter.mp (b y.property)).2
    exact j ((Subtype.ext e : t = y) ▸ m)⟩
  obtain ⟨u,a,v,b,m⟩ := k C ⟨x.val,mem_filter.mpr ⟨x.property,x,rfl,i⟩⟩ l
  obtain ⟨t,rfl,f⟩ := (mem_filter.mp a).2
  obtain ⟨g,q⟩ := mem_sdiff.mp b
  let z : (A : Set V) := ⟨v,g⟩
  obtain ⟨e,r⟩ := (D.induce_arc h t z).mpr m
  refine ⟨e,?_,?_⟩
  · rw [tail,r];exact f
  rw [head,r]
  exact fun w => q (mem_filter.mpr ⟨g,z,rfl,w⟩)

theorem PositiveAtom.cross (a : D.PositiveAtom A) (m : C.Nonempty) (l : C ⊂ A) :
    ∃ x ∈ C, ∃ y ∈ A \ C, D.Arc x y := by
  by_contra! z
  obtain ⟨⟨B,g⟩,s⟩ := a
  have d : Disjoint B (A \ C) :=
    disjoint_left.mpr fun _ i j => disjoint_left.mp g.disjoint (mem_sdiff.mp j).1 i
  have v : D.KSides C (B ∪ (A \ C)) := by
    refine ⟨⟨m,g.right.mono subset_union_left,disjoint_left.mpr ?_,?_⟩,g.strong,?_⟩
    · intro x i j
      rcases mem_union.mp j with b|b
      · exact disjoint_left.mp g.disjoint (l.1 i) b
      exact (mem_sdiff.mp b).2 i
    · intro x i y j
      exact (mem_union.mp j).elim (g.missing x (l.1 i) y) (z x i y)
    rw [card_union_of_disjoint d,card_sdiff_of_subset l.1]
    have := g.size
    have := card_lt_card l
    omega
  exact (card_lt_card l).not_ge (s.le.trans v.left_bound)

theorem PositiveAtom.induced_strong (a : D.PositiveAtom A) (h : (A : Set V).Nonempty) :
    (D.induce h).Strong :=
  (induce_strong_iff h).mpr fun _ m l => a.cross m l

omit [Fintype V] in
theorem induced_reverse (D : DGraph V E) (h : (A : Set V).Nonempty) :
    (D.reverse.induce h).Strong ↔ (D.induce h).Strong := by
  have e : (D.reverse.induce h).Arc = (D.induce h).reverse.Arc := by
    funext u v
    apply propext
    rw [induce_arc,reverse_arc,reverse_arc,induce_arc]
  rw [← reverse_strong (D := D.induce h)]
  unfold Strong Reaches
  rw [e]

theorem KAtom.induced_strong (a : D.KAtom A) (h : (A : Set V).Nonempty) :
    (D.induce h).Strong := by
  rcases atom_sign.mp a with b|b
  · exact b.induced_strong h
  exact (D.induced_reverse h).mp ((reverse_atom.mpr b).induced_strong h)

end DGraph

end
end Xu
