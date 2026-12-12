import XuGraph.Chapter03.MinorModels

namespace Xu.UGraph
open Set
variable {V E : Type*} {G : UGraph V E} {S T A B : Set V} {x y z : V}

theorem adj_singletons (a : G.Adj x y) : G.AdjSets {x} {y} := ⟨x,rfl,y,rfl,a⟩

theorem AdjSets.insert_left (a : G.AdjSets A B) (x : V) : G.AdjSets (insert x A) B :=
  a.mono (subset_insert _ _) Subset.rfl

theorem Joined.insert (a : G.Joined A) (h : G.AdjSets {x} A) : G.Joined (insert x A) := by
  rw [← singleton_union]
  exact (Joined.singleton G x).of_edge a h

def Connector (G : UGraph V E) (S : Set V) (x y : V) (A : Set V) :=
  A ⊆ S ∧ G.Joined A ∧
    ((A = ∅ ∧ G.Adj x y) ∨ (G.AdjSets {x} A ∧ G.AdjSets {y} A))

theorem Connector.direct (S : Set V) (a : G.Adj x y) : G.Connector S x y ∅ :=
  ⟨empty_subset _,fun _ _ _ h => h.elim,.inl ⟨rfl,a⟩⟩

theorem Connector.left (c : G.Connector S x y A) : G.Joined (insert x A) := by
  rcases c.2.2 with ⟨rfl,_⟩|h
  · simpa only [insert_empty_eq] using Joined.singleton G x
  exact c.2.1.insert h.1

theorem Connector.to_end (c : G.Connector S x y A) : G.AdjSets (insert x A) {y} := by
  rcases c.2.2 with ⟨rfl,h⟩|h
  · simpa only [insert_empty_eq] using adj_singletons h
  exact h.2.symm.insert_left x

theorem Connector.continue (c : G.Connector S x y A) (m : y ∈ S) (d : G.Adj y z) :
    G.Connector S x z (insert y A) := by
  refine ⟨insert_subset m c.1,?_,.inr ⟨?_,z,rfl,y,mem_insert _ _,G.adj_symm d⟩⟩
  · rcases c.2.2 with ⟨rfl,_⟩|h
    · simpa only [insert_empty_eq] using Joined.singleton G y
    exact c.2.1.insert h.2
  rcases c.2.2 with ⟨rfl,a⟩|h
  · simpa only [insert_empty_eq] using adj_singletons a
  exact h.1.mono Subset.rfl (subset_insert _ _)

theorem Joined.connector (h : G.Joined T) (u : x ∈ T) (v : y ∈ T) (n : x ≠ y)
    (s : ∀ w ∈ T, w ≠ x → w ≠ y → w ∈ S) : ∃ A, G.Connector S x y A := by
  by_contra f
  let P (w : V) := w = x ∨ ∃ A, G.Connector S x w A
  have move (a : V) (m : a ∈ T) (b : V) (d : G.Adj a b) (i : P a) : P b := by
    by_cases q : a = x
    · subst a;exact .inr ⟨_,.direct S d⟩
    obtain ⟨A,c⟩ := i.resolve_left q
    have r : a ≠ y := by rintro rfl; exact f ⟨_,c⟩
    exact .inr ⟨_,c.continue (s a m q r) d⟩
  have l : G.StableOn T P := fun a m b k d => ⟨move a m b d,move b k a (G.adj_symm d)⟩
  exact f ((h P l x u y v (.inl rfl)).resolve_left n.symm)

theorem Connector.meet (c : G.Connector S x y A) (d : G.Connector S y z B)
    (m : ¬ Disjoint A B) :
    ∃ U ⊆ S, G.Joined U ∧ G.AdjSets {x} U ∧ G.AdjSets {y} U ∧ G.AdjSets {z} U := by
  obtain ⟨v,a,b⟩ := not_disjoint_iff.mp m
  have l := c.2.2.resolve_left (fun w => (show v ∉ (∅ : Set V) by simp) (w.1 ▸ a))
  have r := d.2.2.resolve_left (fun w => (show v ∉ (∅ : Set V) by simp) (w.1 ▸ b))
  exact ⟨A ∪ B,union_subset c.1 d.1,c.2.1.of_inter d.2.1 ⟨v,a,b⟩,
    l.1.mono Subset.rfl subset_union_left,l.2.mono Subset.rfl subset_union_left,
    r.2.mono Subset.rfl subset_union_right⟩

end Xu.UGraph
