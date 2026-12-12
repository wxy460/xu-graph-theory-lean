import XuGraph.Chapter01.HamiltonDelete
import XuGraph.Chapter01.OddCycleCounts
import XuGraph.Chapter01.Parts
import XuGraph.Chapter01.Extrema

namespace Xu
open Finset
variable {V E : Type*} [Fintype V] {x y : V}

theorem Chain.span_length {R : E → V → V → Prop} (p : Chain R x y)
    (nd : p.Simple) (all : ∀ u, u ∈ p.vertices) : p.length + 1 = Fintype.card V := by
  classical
  have full : p.vertices.toFinset = univ := eq_univ_of_forall fun v => List.mem_toFinset.mpr (all _)
  have size := congrArg card full
  rwa [List.toFinset_card_of_nodup nd,p.length_vertices,card_univ] at size

namespace UGraph
variable (G : UGraph V E)

theorem close_span (order : 3 ≤ G.order) (p : G.Walk x y) (nd : p.Simple)
    (all : ∀ v, v ∈ p.vertices) (edge : G.Adj y x) : G.Hamiltonian := by
  obtain ⟨e,h⟩ := edge
  have l := p.span_length nd all
  unfold UGraph.order at order
  exact ⟨y,.cons e h p,Chain.cycle_cons (ends := G.ends) (fun _ _ _ a => a) h p nd (by omega),
    fun u => List.mem_cons_of_mem y (all u)⟩

theorem complete_hamilton (c : G.Complete) (order : 3 ≤ G.order) : G.Hamiltonian := by
  letI := G.vertices
  have total : Chain.Comparable G.step := fun x y h => .inl (c.2 x y h)
  obtain ⟨x,y,p,nd,all⟩ := Chain.span total univ univ_nonempty
  have span (u : V) := (all u).mpr (mem_univ _)
  have eq := p.span_length nd span
  unfold UGraph.order at order
  exact G.close_span order p nd span (c.2 _ _ (p.simple_endpoints nd (by omega)).symm)

theorem odd_bipartite (h : G.Bipartite) (odd : Odd G.order) : G.NonHamiltonian := by
  obtain ⟨f,_,color⟩ := h
  rintro ⟨a,p,hp⟩
  have even := (Chain.parity_of_coloring (R := G.step) f
    (fun e x y r => color x y ⟨e,r⟩) p).mpr rfl
  rw [hp.length_eq] at even
  exact Nat.not_even_iff_odd.mpr odd even

omit [Fintype V] in
theorem hamilton_regular_subgraph {p : G.Walk x x} (h : p.HamiltonCycle) [DecidableEq V]
    [DecidableEq E] : (G.onEdges p.edges.toFinset).Regular 2 := by
  intro v
  have eq : G.degreeOn p.edges.toFinset v = (G.onEdges p.edges.toFinset).degree v :=
    sum_subtype _ (p := fun i => i ∈ p.edges.toFinset) (fun _ => Iff.rfl)
      (fun i => multiplicity v (G.ends i))
  rw [← eq,degreeOn,List.sum_toFinset _ h.1.2.2]
  have n := List.nodup_iff_count_le_one.mp h.1.2.1 v
  have m := List.count_pos_iff.mpr (h.1.mem_tail (h.2 v))
  have count := G.walk_incidence_count p v
  unfold Chain.edgeSum at count
  omega

theorem hamilton_parts (h : G.Hamiltonian) {f : V → Bool} (part : G.Bipartition f) :
    #{v | f v = true} = #{v | f v = false} := by
  classical
  obtain ⟨a,p,hp⟩ := h
  apply (G.onEdges p.edges.toFinset).regular_parts _ (by decide : 0 < 2)
    (G.hamilton_regular_subgraph hp)
  refine ⟨part.1,?_⟩
  rintro u v ⟨e,m⟩
  exact part.2 _ _ ⟨e.val,m⟩

theorem hamilton_equally_bipartite (h : G.Hamiltonian) (b : G.Bipartite) : G.EquallyBipartite := by
  obtain ⟨f,hf⟩ := b
  refine ⟨f,hf,⟨Fintype.equivOfCardEq ?_⟩⟩
  rw [Fintype.card_subtype,Fintype.card_subtype,G.hamilton_parts h hf]

end UGraph
end Xu
