import XuGraph.Chapter07.AtomBounds
import XuGraph.Chapter04.SmallConnectivity

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace UGraph
variable [Fintype V] {A B C S : Finset V}

theorem KAtom.fringe_parts (a : G.KAtom A) (t : G.VertexTransitive) :
    ∃ r, G.vertexConnectivity = r * G.atomicNumber := by
  let b := (atom_positive.mp a).partition (transit_symmetric.mp t)
  let P := OrbitPartition.parts G.symmetric.PositiveAtom
  let T := G.symmetric.fringe A
  let Q := P.filter (· ⊆ T)
  have u : Q.biUnion id = T := by
    ext x
    constructor
    · intro i
      obtain ⟨B,j,k⟩ := mem_biUnion.mp i
      exact (mem_filter.mp j).2 k
    intro i
    obtain ⟨B,⟨v,j⟩,_⟩ := b.incidence x
    have d := atom_separator.mpr (atom_positive.mp a).1.choose_spec.separator
    have k := ((atom_positive.mpr v).separator d).mp ⟨x,mem_inter.mpr ⟨j,i⟩⟩
    exact mem_biUnion.mpr ⟨B,mem_filter.mpr ⟨OrbitPartition.mem_parts.mpr v,k⟩,j⟩
  have l : (Q : Set (Finset V)).PairwiseDisjoint id :=
    fun _ i _ j => b.pairwise (mem_filter.mp i).1 (mem_filter.mp j).1
  refine ⟨Q.card,?_⟩
  have e : T.card = G.vertexConnectivity :=
    (atom_positive.mp a).1.choose_spec.card.trans G.symmetric_vertex
  rw [← e,← u,card_biUnion l]
  exact (sum_congr rfl (g := fun _ => G.atomicNumber) fun _ h =>
    b.size (OrbitPartition.mem_parts.mp (mem_filter.mp h).1)).trans
    (by rw [sum_const,smul_eq_mul])

theorem KAtom.strict (a : G.KAtom A) (t : G.VertexTransitive) :
    G.atomicNumber < G.vertexConnectivity := by
  have p := atom_positive.mp a
  have h := p.1.choose_spec
  have z := p.partition (transit_symmetric.mp t)
  obtain ⟨e,i,j⟩ := G.symmetric.strong_iff_cut.mp h.strong A
    (coe_nonempty.mpr h.left) (z.outside p)
  obtain ⟨B,⟨q,k⟩,_⟩ := z.incidence (G.symmetric.head e)
  have b := atom_positive.mpr q
  have d : A ≠ B := fun r => j (r.symm ▸ k)
  have f : G.Adj (G.symmetric.tail e) (G.symmetric.head e) := G.paired_arc.mp ⟨e,rfl⟩
  have u := a.contacts b i k f d
  have v := b.contacts a k i (G.adj_symm f) d.symm
  rw [← G.symmetric_vertex]
  change G.symmetric.atomicNumber < _
  by_contra! n
  have eq : G.symmetric.fringe A = B :=
    (eq_of_subset_of_card_le u (by rw [h.card,q.2];exact n)).symm
  have eq' : G.symmetric.fringe B = A :=
    (eq_of_subset_of_card_le v (by rw [q.1.choose_spec.card,p.2];exact n)).symm
  obtain ⟨y,l⟩ := h.right
  have w : y ∉ A ∪ B := by
    rw [← eq]
    have m : y ∈ G.symmetric.exterior A := h.exterior_eq.symm ▸ l
    exact mem_compl.mp m
  obtain ⟨g,r,o⟩ := G.symmetric.strong_iff_cut.mp h.strong (A ∪ B : Finset V)
    ⟨_,mem_union.mpr (.inl i)⟩ ⟨y,w⟩
  have m := not_or.mp (fun x => o (mem_union.mpr x))
  rcases mem_union.mp r with t|t
  · exact m.2 (eq ▸ DGraph.mem_fringe.mpr ⟨m.1,_,t,⟨g,rfl⟩⟩)
  exact m.1 (eq' ▸ DGraph.mem_fringe.mpr ⟨m.2,_,t,⟨g,rfl⟩⟩)

theorem KAtom.multiple (a : G.KAtom A) (t : G.VertexTransitive) :
    ∃ r, 2 ≤ r ∧ G.vertexConnectivity = r * G.atomicNumber := by
  obtain ⟨r,h⟩ := a.fringe_parts t
  refine ⟨r,?_,h⟩
  have l := a.strict t
  by_contra! f
  have e := Nat.mul_le_mul_right G.atomicNumber (show r ≤ 1 by omega)
  rw [one_mul] at e
  omega

end UGraph

end
end Xu
