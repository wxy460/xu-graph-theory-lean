import XuGraph.Chapter07.PartBoundary

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace DGraph
variable {D : DGraph V E} {A B C F₀ T S U : Finset V} [Fintype V]

theorem no_atom_complete (q : ∀ u v, u ≠ v → D.Arc u v) (a : D.KAtom A) : False := by
  have h := D.vertex_complete q
  obtain ⟨i,j⟩ := atomic_bounds a
  omega

theorem atomic_complete (q : ∀ u v, u ≠ v → D.Arc u v) : D.atomicNumber = 0 := by
  have e : {n | ∃ A, D.Fragment A ∧ A.card = n} = (∅ : Set ℕ) := by
    apply Set.eq_empty_of_forall_notMem
    rintro _ ⟨A,a,_⟩
    obtain ⟨B,b⟩ := a.has_atom
    exact no_atom_complete q b
  rw [atomicNumber,e,Nat.sInf_empty]

variable [Fintype E] [DecidableEq V]

theorem PositiveAtom.lower (a : D.PositiveAtom A) (s : D.Simple) (t : D.VertexTransitive) :
    D.atomicNumber ≤ D.vertexConnectivity := by
  obtain ⟨B,g⟩ := a.1
  rw [← a.2,← g.card]
  exact part_le_fringe s (a.partition t) a g.strong

theorem connectivity_atomic (s : D.Simple) (c : D.Strong) (t : D.VertexTransitive) :
    D.atomicNumber ≤ D.vertexConnectivity := by
  by_cases q : ∃ x y, x ≠ y ∧ ¬D.Arc x y
  · obtain ⟨A,a⟩ := has_atom c q
    rcases atom_sign.mp a with p|p
    · exact p.lower s t
    rw [← reverse_atomic,← reverse_vertex]
    exact (reverse_atom.mpr p).lower (D.reverse_simple s) (transit_reverse.mp t)
  push Not at q
  rw [atomic_complete q]
  exact Nat.zero_le _

theorem PositiveAtom.asym_bound (a : D.PositiveAtom A) (s : D.Simple) (t : D.VertexTransitive)
    (o : ∀ u v, D.Arc u v → ¬D.Arc v u) : 2 * D.minDegree + 1 ≤ 3 * D.vertexConnectivity := by
  have b := a.partition t
  obtain ⟨x,i⟩ := b.nonempty a
  have u := blocks_asym s o i
  rw [(part_regular b a i A a x i).2,a.2] at u
  have v : D.outBlock (D.fringe A) x ≤ (D.fringe A).card :=
    card_le_card (filter_subset _ _)
  rw [part_difference s b a i,a.1.choose_spec.card] at v
  have := a.lower s t
  omega

theorem reverse_minimum (s : D.Simple) (t : D.VertexTransitive) :
    D.reverse.minDegree = D.minDegree := by
  apply D.reverse.regular_min
  intro x
  rw [(D.reverse_degrees x).1,(D.reverse_degrees x).2]
  exact (transit_min s t x).symm

theorem transit_lower [Nontrivial V] (s : D.Simple) (c : D.Strong) (t : D.VertexTransitive) :
    (D.minDegree + 2) / 2 ≤ D.vertexConnectivity ∧
    ((∀ u v, D.Arc u v → ¬D.Arc v u) → (2 * D.minDegree + 3) / 3 ≤ D.vertexConnectivity) := by
  by_cases q : ∃ x y, x ≠ y ∧ ¬D.Arc x y
  · obtain ⟨A,a⟩ := has_atom c q
    constructor
    · have h := a.1.degree_bound s
      have := connectivity_atomic s c t
      rw [a.2] at h
      omega
    intro o
    rcases atom_sign.mp a with p|p
    · have := p.asym_bound s t o
      omega
    have h := (reverse_atom.mpr p).asym_bound (D.reverse_simple s) (transit_reverse.mp t)
      (fun u v a b => o _ _ (D.reverse_arc.mp a) (D.reverse_arc.mp b))
    rw [reverse_minimum s t,reverse_vertex] at h
    omega
  push Not at q
  have l := Fintype.one_lt_card (α := V)
  have k := D.vertex_complete q
  have g := D.simple_min_le s
  unfold order at g k
  constructor <;> intros <;> omega

theorem single_bounds [Subsingleton V] (s : D.Simple) :
    D.Strong ∧ D.VertexTransitive ∧ (∀ u v, D.Arc u v → ¬D.Arc v u) ∧
    D.minDegree = 0 ∧ D.vertexConnectivity = 0 ∧
    D.vertexConnectivity < (D.minDegree + 2) / 2 ∧
    D.vertexConnectivity < (2 * D.minDegree + 3) / 3 := by
  have g := D.simple_min_le s
  have n := Fintype.card_le_one_iff_subsingleton.mpr (inferInstance : Subsingleton V)
  have k := D.vertex_complete (fun x y d => (d (Subsingleton.elim x y)).elim)
  unfold order at g k
  exact ⟨fun x y => Subsingleton.elim x y ▸ Relation.ReflTransGen.refl,
    fun _ _ => ⟨1,Subsingleton.elim _ _⟩,fun _ _ e => (D.arc_distinct s e (Subsingleton.elim _ _)).elim,
    by omega,by omega,by omega,by omega⟩

end DGraph

end
end Xu
