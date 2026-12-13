import XuGraph.Chapter07.LambdaOrbits

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace DGraph
variable {D : DGraph V E} {A B C F₀ T S U : Finset V} [Fintype E]

variable [Fintype V] [DecidableEq V]

theorem LAtom.positive (a : D.LAtom A) (s : D.Simple) (t : D.VertexTransitive) :
    D.PositiveLAtom A := by
  rcases latom_sign.mp a with h|h
  · exact h
  obtain ⟨c,g,e⟩ := negative_lambda.mp h.1
  exact ⟨⟨c,g,((D.balanced_iff.mp (vertex_balanced s t)) A g.1).trans e⟩,h.2⟩

omit [DecidableEq V] in
theorem LAtom.edge_singleton (a : D.LAtom A) (s : D.Simple) (t : D.EdgeTransitive) :
    A.card = 1 := by
  have i := coe_nonempty.mpr a.1.nonempty
  have c : D.Strong := a.1.elim (fun g => g.1) (fun g => reverse_strong.mp g.1)
  refine t.singleton c i a.1.outside (a.induced_strong i) (fun p d => ?_)
  rcases latom_sign.mp a with b|b
  · exact b.disjoint (b.move s p) d
  exact b.disjoint (b.move s p) d

omit [Fintype E] [DecidableEq V] [Fintype V] in
theorem part_exits {P : Finset V → Prop} (b : OrbitPartition D.Arc P m)
    (c : D.Strong) (a : P A) (u : V) (j : u ∈ A) : ∃ v ∉ A, D.Arc u v := by
  obtain ⟨e,i,k⟩ := D.strong_iff_cut.mp c A (coe_nonempty.mpr (b.nonempty a)) (b.outside a)
  obtain ⟨p,r,h⟩ := b.into a a i j
  refine ⟨_,?_,r ▸ (p.property (D.tail e) (D.head e)).mp ⟨e,rfl⟩⟩
  intro f
  apply k
  exact (mem_map' p.val.toEmbedding).mp (h.symm ▸ f)

theorem vertex_max_edge (s : D.Simple) (c : D.Strong) (t : D.VertexTransitive) :
    D.edgeConnectivity = D.minDegree := by
  refine le_antisymm D.edge_minDegree ?_
  cases subsingleton_or_nontrivial V with
  | inl h =>
    haveI := D.vertices
    have g := D.simple_min_le s
    rw [order,Fintype.card_eq_one_iff.mpr ⟨Classical.arbitrary V,
      fun _ => Subsingleton.elim _ _⟩] at g
    omega
  | inr h =>
    obtain ⟨A,a⟩ := has_latom c
    obtain ⟨x,i⟩ := a.1.nonempty
    have p := a.positive s t
    have g := D.exits_bound (S := A) s i (part_exits (p.partition s t) c p)
    exact (D.min_lesser x).trans ((min_le_left _ _).trans (g.trans p.1.2.2.le))

theorem regular_min (D : DGraph V E) (r : D.Regular k) :
    D.minDegree = k := by
  rcases D.min_attained with ⟨x,e⟩|⟨x,e⟩
  · exact e.symm.trans (r x).1
  exact e.symm.trans (r x).2

theorem transit_min (s : D.Simple) (t : D.VertexTransitive) : D.Regular D.minDegree := by
  obtain ⟨x⟩ := D.vertices
  have r := vertex_regular s t x
  rw [D.regular_min r]
  exact r

end DGraph

end
end Xu
