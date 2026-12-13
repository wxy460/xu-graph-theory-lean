import XuGraph.Chapter07.AtomInduced
import XuGraph.Chapter07.AtomDegree
import XuGraph.Chapter07.PartStabilizer
import XuGraph.Chapter07.UndirectedAtoms

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace DGraph
variable {D : DGraph V E} {A B C F₀ T S U : Finset V} [Fintype V]

theorem KSides.move (h : D.KSides A B) (p : D.pointGroup) :
    D.KSides (A.map p.val.toEmbedding) (B.map p.val.toEmbedding) := by
  refine ⟨⟨h.left.map,h.right.map,(disjoint_map _).mpr h.disjoint,?_⟩,h.strong,
    by rw [card_map,card_map];exact h.size⟩
  intro x i y j t
  obtain ⟨u,m,rfl⟩ := mem_map.mp i
  obtain ⟨v,n,rfl⟩ := mem_map.mp j
  exact h.missing _ m _ n ((p.property u v).mpr t)

theorem move_fringe (D : DGraph V E) (p : D.pointGroup) (A : Finset V) :
    D.fringe (A.map p.val.toEmbedding) = (D.fringe A).map p.val.toEmbedding := by
  ext y
  obtain ⟨y,rfl⟩ := p.val.surjective y
  change p.val.toEmbedding y ∈ _ ↔ p.val.toEmbedding y ∈ _
  rw [mem_fringe,mem_map',mem_map',mem_fringe]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨x,j,h⟩
    obtain ⟨u,m,rfl⟩ := mem_map.mp j
    exact ⟨u,m,(p.property u y).mpr h⟩
  rintro ⟨u,m,h⟩
  exact ⟨_,mem_map_of_mem _ m,(p.property u y).mp h⟩

theorem PositiveAtom.move (h : D.PositiveAtom A) (p : D.pointGroup) :
    D.PositiveAtom (A.map p.val.toEmbedding) := by
  obtain ⟨⟨B,g⟩,s⟩ := h
  exact ⟨⟨_,g.move p⟩,(card_map _).trans s⟩

theorem NegativeAtom.move (h : D.NegativeAtom A) (p : D.pointGroup) :
    D.NegativeAtom (A.map p.val.toEmbedding) := by
  obtain ⟨⟨B,g⟩,s⟩ := h
  exact ⟨⟨_,g.move p⟩,(card_map _).trans s⟩

theorem PositiveAtom.partition (h : D.PositiveAtom A) (t : D.VertexTransitive) :
    OrbitPartition D.Arc D.PositiveAtom D.atomicNumber := by
  refine ⟨⟨A,h⟩,t,fun a => a.1.choose_spec.left,?_,fun a => a.2,
    fun a => a.move,fun a b => a.disjoint b⟩
  rintro C ⟨⟨T,g⟩,_⟩
  obtain ⟨y,j⟩ := g.right
  exact ⟨y,fun i => disjoint_left.mp g.disjoint i j⟩

theorem NegativeAtom.partition (h : D.NegativeAtom A) (t : D.VertexTransitive) :
    OrbitPartition D.Arc D.NegativeAtom D.atomicNumber := by
  refine ⟨⟨A,h⟩,t,fun a => a.1.choose_spec.right,?_,fun a => a.2,
    fun a => a.move,fun a b => a.disjoint b⟩
  rintro C ⟨⟨T,g⟩,_⟩
  obtain ⟨y,j⟩ := g.left
  exact ⟨y,fun i => disjoint_left.mp g.disjoint j i⟩

theorem PositiveAtom.decomposition (a : D.PositiveAtom A) (t : D.VertexTransitive)
    (s : D.Simple) (i : (A : Set V).Nonempty) :
    (D.induce i).VertexTransitive ∧ 1 < (OrbitPartition.parts D.PositiveAtom).card ∧
    (∀ x, ∃! B, D.PositiveAtom B ∧ x ∈ B) ∧
    ∀ B, D.PositiveAtom B → ∀ j : (B : Set V).Nonempty, (D.induce j).Isomorphic (D.induce i) :=
  let b := a.partition t
  ⟨b.induced_transitive a i,b.many,b.incidence,fun _ c j => b.induced_iso s c a j i⟩

theorem KAtom.divides (a : D.KAtom A) (t : D.VertexTransitive) :
    ∃ k, 2 ≤ k ∧ D.order = k * A.card := by
  rw [a.2]
  rcases atom_sign.mp a with b|b
  · exact ⟨_,(b.partition t).many,(b.partition t).order⟩
  exact ⟨_,(b.partition t).many,(b.partition t).order⟩

theorem KAtom.prime (a : D.KAtom A) (t : D.VertexTransitive)
    (p : Nat.Prime D.order) : A.card = 1 := by
  rw [a.2]
  rcases atom_sign.mp a with b|b
  · exact (b.partition t).prime p
  exact (b.partition t).prime p

theorem max_vertex_of_singletons [Fintype E] [DecidableEq V] (s : D.Simple) (c : D.Strong)
    (h : ∀ A, D.KAtom A → A.card = 1) :
    D.vertexConnectivity = D.edgeConnectivity ∧ D.edgeConnectivity = D.minDegree := by
  by_cases p : ∃ x y, x ≠ y ∧ ¬D.Arc x y
  · obtain ⟨A,a⟩ := has_atom c p
    exact (a.singleton_iff s).mp (h A a)
  push Not at p
  have b := D.vertex_complete p
  have := D.simple_min_le s
  obtain ⟨l,r⟩ := D.whitney
  constructor <;> omega

theorem prime_connectivity [Fintype E] [DecidableEq V] (s : D.Simple) (c : D.Strong)
    (t : D.VertexTransitive) (p : Nat.Prime D.order) :
    D.vertexConnectivity = D.edgeConnectivity ∧ D.edgeConnectivity = D.minDegree :=
  max_vertex_of_singletons s c fun _ a => a.prime t p

end DGraph

end
end Xu
