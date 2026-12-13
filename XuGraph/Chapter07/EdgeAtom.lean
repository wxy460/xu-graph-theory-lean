import XuGraph.Chapter07.AtomOrbits

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace DGraph
variable {D : DGraph V E} {A B C F₀ T S U : Finset V} [Fintype V]

omit [Fintype V] in
theorem EdgeTransitive.singleton (t : D.EdgeTransitive) (c : D.Strong)
    (i : (A : Set V).Nonempty) (h : ∃ y, y ∉ A) (u : (D.induce i).Strong)
    (v : ∀ p : D.pointGroup, A ≠ A.map p.val.toEmbedding → Disjoint A (A.map p.val.toEmbedding)) :
    A.card = 1 := by
  have q : 0 < A.card := card_pos.mpr (coe_nonempty.mp i)
  by_contra d
  obtain ⟨x,j,y,k,l⟩ := one_lt_card.mp (show 1 < A.card by omega)
  have f : ({x} : Finset V) ⊂ A := ⟨singleton_subset_iff.mpr j,fun b => l (mem_singleton.mp (b k)).symm⟩
  obtain ⟨a,w,z,m,e,b⟩ := (induce_strong_iff i).mp u _ (singleton_nonempty x) f
  obtain ⟨g,s,r⟩ := D.strong_iff_cut.mp c A i h
  obtain ⟨p,o,n⟩ := t e g
  have o' : p.val a = D.tail g := by simpa only [tail,b] using o
  have n' : p.val z = D.head g := by simpa only [head,b] using n
  have w' : D.tail g ∈ A.map p.val.toEmbedding :=
    mem_map.mpr ⟨a,f.1 w,o'⟩
  have j' : D.head g ∈ A.map p.val.toEmbedding :=
    mem_map.mpr ⟨z,(mem_sdiff.mp m).1,n'⟩
  have eq : A = A.map p.val.toEmbedding := by
    by_contra ne
    exact disjoint_left.mp (v p ne) s w'
  exact r (eq.symm ▸ j')

theorem KAtom.outside (a : D.KAtom A) : ∃ y, y ∉ A := by
  rcases a.1 with ⟨B,h⟩|⟨B,h⟩
  · obtain ⟨y,j⟩ := h.right
    exact ⟨y,fun i => disjoint_left.mp h.disjoint i j⟩
  obtain ⟨y,j⟩ := h.left
  exact ⟨y,fun i => disjoint_left.mp h.disjoint j i⟩

theorem KAtom.edge_singleton (a : D.KAtom A) (t : D.EdgeTransitive) : A.card = 1 := by
  have i := coe_nonempty.mpr a.1.nonempty
  refine t.singleton a.strong i a.outside (a.induced_strong i) (fun p d => ?_)
  rcases atom_sign.mp a with b|b
  · exact b.disjoint (b.move p) d
  exact b.disjoint (b.move p) d

theorem edge_maximum [Fintype E] [DecidableEq V] (s : D.Simple) (c : D.Strong)
    (t : D.EdgeTransitive) :
    D.vertexConnectivity = D.edgeConnectivity ∧ D.edgeConnectivity = D.minDegree :=
  max_vertex_of_singletons s c fun _ a => a.edge_singleton t

end DGraph

end
end Xu
