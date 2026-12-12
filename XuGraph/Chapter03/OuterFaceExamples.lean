import XuGraph.Chapter03.UniqueOuterCycle
import XuGraph.Chapter03.MinorExample
import XuGraph.Chapter01.Fan

namespace Xu.UGraph
open Set
open scoped Classical

theorem Representation.exterior_cycle {V E : Type*} {G : UGraph V E}
    [Fintype V] [Fintype E] (R : G.PlaneGraph) (s : G.Simple) (h : G.Robust univ)
    {C : Finset E} (c : G.Peripheral C) :
    ∃ T : G.PlaneGraph, ∀ e, e ∈ T.boundary T.exterior ↔ e ∈ C := by
  obtain ⟨U,k,_⟩ := R.peripheral_face c
  refine ⟨R.turned U,(R.turned U).boundary_exact s.1 h c.1 ?_⟩
  intro e m
  obtain ⟨t,i,p⟩ := (k e).mpr m
  exact ⟨t,i,R.turned_boundary U (R.edge_mem e t) p.1,fun a =>
    (R.turned U).exterior.outside (interior_subset a) ((R.turned U).edge_mem e t)⟩

theorem three_isolated_outer :
    threeIsolated.Outerplanar ∧ (∀ x, threeIsolated.ConnectedVertex x) ∧
    threeIsolated.NonHamiltonian :=
  ⟨outer_of_apex (planar_small_order (by decide)),fan_counter.2.2.1,fan_counter.2.2.2.2⟩

namespace Diamond

def ends : Fin 5 → Fin 4 × Fin 4 := ![(0,2),(2,1),(1,3),(3,0),(2,3)]

abbrev graph := Grid.graph ends

theorem simple : graph.Simple := by
  unfold Simple Loop Function.Injective
  decide +kernel

theorem outer : graph.Outerplanar := by
  apply fig320_left.of_adj (Function.Embedding.refl _)
  have k : ∀ i, ∃ j : Fin 6, j ≠ 0 ∧ Kfour.ends j = graph.ends i := by decide +kernel
  rintro u v _ ⟨i,d⟩
  obtain ⟨j,n,m⟩ := k i
  exact ⟨⟨j,n⟩,m.trans d⟩

def ring : List (Fin 5 × Fin 4) := [(0,2),(1,1),(2,3),(3,0)]

def rim : Finset (Fin 5) := (ring.map Prod.fst).toFinset

def face : Finset (Fin 5) := {0,4,3}

theorem ham : graph.HamiltonEdges rim := by
  have a : Rim.walk graph 0 0 ring = true := by decide +kernel
  obtain ⟨p,e,v⟩ := Rim.walk_sound graph _ _ _ a
  refine ⟨⟨0,p,⟨?_,?_,?_⟩,fun i => by rw [e];exact List.mem_toFinset⟩,by decide⟩
  · rw [Chain.length,e];decide
  · rw [v];decide
  rw [Chain.Trail,e];decide

theorem block : graph.Block :=
  (outer.hamilton_iff (by decide)).mp (hamilton_edges_iff.mpr ⟨_,ham⟩)

theorem triangle : graph.Peripheral face := by
  have k : aside (0 : Fin 4) 2 3 = {1} := by
    ext i
    simp only [aside,mem_setOf_eq,mem_singleton_iff]
    fin_cases i <;> decide
  apply triangle_peripheral simple (x := 0) (y := 2) (z := 3)
    (a := 0) (b := 4) (c := 3) rfl rfl rfl
  rw [k]
  exact Joined.singleton _ _

theorem two_drawings :
    (∃ R : graph.PlaneGraph, ∀ e, e ∈ R.boundary R.exterior ↔ e ∈ rim) ∧
    (∃ T : graph.PlaneGraph, (∀ e, e ∈ T.boundary T.exterior ↔ e ∈ face) ∧
      ¬T.touches T.exterior 1 ∧ ¬graph.HamiltonEdges (T.boundary T.exterior).toFinset) := by
  obtain ⟨R,U,k,r⟩ := outer
  have f := R.exterior_unique.unique k R.exterior_spec
  subst U
  obtain ⟨T,t⟩ := R.exterior_cycle simple block.robust triangle
  refine ⟨⟨R,fun e => ?_⟩,T,t,?_,?_⟩
  · rw [(R.outer_boundary_unique simple (by decide) block _ r rim).mp ham]
    exact Set.mem_toFinset.symm
  · intro g
    obtain ⟨e,m,j⟩ := T.edge_at_touch g (by decide : (1 : Fin 4) ≠ 2)
      ⟨1,Sym2.eq_swap⟩
    have a : ∀ i ∈ face, (1 : Fin 4) ∉ graph.ends i := by decide +kernel
    exact a e ((t _).mp m) j
  intro a
  have b : (T.boundary T.exterior).toFinset = face := by ext i;rw [Set.mem_toFinset,t]
  rw [b] at a
  exact (by decide : face.card ≠ graph.order) a.2

end Diamond

namespace ParallelTriangle

def ends : Fin 4 → Fin 3 × Fin 3 := ![(0,1),(1,2),(2,0),(0,1)]
abbrev graph := Grid.graph ends

theorem two_cycles : graph.Outerplanar ∧
    ∃ A B, A ≠ B ∧ graph.HamiltonEdges A ∧ graph.HamiltonEdges B := by
  refine ⟨outer_of_apex (planar_small_order (by decide)),{0,1,2},{3,1,2},by decide,
    ⟨⟨0,.cons 0 (y := 1) rfl (.cons 1 (y := 2) rfl (.cons 2 rfl (.nil 0))),?_,?_⟩,by decide⟩,
    ⟨⟨0,.cons 3 (y := 1) rfl (.cons 1 (y := 2) rfl (.cons 2 rfl (.nil 0))),?_,?_⟩,by decide⟩⟩
  all_goals simp only [Chain.IsCycle,Chain.vertices,Chain.Trail,Chain.length,Chain.edges]
  all_goals decide +kernel

end ParallelTriangle
end Xu.UGraph
