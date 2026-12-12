import XuGraph.Chapter01.HamiltonPorts

namespace Xu.Decision

variable {V E : Type*} (G : UGraph V E) (D : DGraph V E)

theorem undirected_path : (∃ x y, Chain.HamiltonPath G.step x y) ↔ Traceable G.Adj := by
  have ok : Chain.Compatible G.step G.ends := fun _ _ _ h => h
  exact exists_congr fun _ => exists_congr fun _ => (span_iff ok).symm

theorem directed_path : (∃ x y, Chain.HamiltonPath D.step x y) ↔ Traceable D.Arc :=
  exists_congr fun _ => exists_congr fun _ => (span_iff D.compatible).symm

theorem directed_cycle_to_path : D.Hamiltonian ↔
    ∃ x y, D.Arc y x ∧ ∃ u v, Chain.HamiltonPath (asDigraph (pin D.Arc x y false)).step u v := by
  simp only [directed,directed_path,asDigraph_arc]
  exact tour_via_paths D.Arc false (by simp)

variable [Fintype V]

theorem undirected_cycle_to_path (n : G.order ≠ 2) : G.Hamiltonian ↔
    ∃ x y, G.Adj y x ∧ ∃ u v, Chain.HamiltonPath (asGraph (pin G.Adj x y true)).step u v := by
  have sym : Std.Symm G.Adj := ⟨fun _ _ => G.adj_symm⟩
  simp only [undirected G n,undirected_path,asGraph_adj (pin_symm sym _ _)]
  exact tour_via_paths G.Adj true (fun _ => sym)

theorem directed_path_to_cycle : (∃ x y, Chain.HamiltonPath D.step x y) ↔
    (asDigraph (cone D.Arc)).Hamiltonian := by
  letI := D.vertices
  rw [directed_path,directed,asDigraph_arc,cone_iff]

theorem undirected_path_to_cycle : (∃ x y, Chain.HamiltonPath G.step x y) ↔
    G.order = 1 ∨ (asGraph (cone G.Adj)).Hamiltonian := by
  letI := G.vertices
  rw [undirected_path]
  by_cases n : G.order = 1
  · haveI : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp n.le
    obtain ⟨x⟩ := G.vertices
    exact iff_of_true ⟨x,x,.nil _,List.nodup_singleton _,fun v =>
      List.mem_singleton.mpr (Subsingleton.elim _ _)⟩ (.inl n)
  have sym : Std.Symm (cone G.Adj) := extend_symm ⟨fun _ _ => G.adj_symm⟩ _
  have large : (asGraph (cone G.Adj)).order ≠ 2 := by
    rw [UGraph.order,Fintype.card_option]
    unfold UGraph.order at n
    omega
  rw [or_iff_right n,undirected _ large,asGraph_adj sym,cone_iff]

variable [Nonempty V]

theorem both_ways (n : G.order ≠ 2) :
    G.Hamiltonian ↔ (asDigraph G.Adj).Hamiltonian := by
  rw [undirected G n,directed,asDigraph_arc]

theorem bipartite_reduction : (asGraph (ports D.Arc)).Bipartite ∧
    (D.Hamiltonian ↔ (asGraph (ports D.Arc)).Hamiltonian) := by
  have large : (asGraph (ports D.Arc)).order ≠ 2 := by
    rw [UGraph.order,port_order]
    omega
  refine ⟨ports_bipartite _,?_⟩
  rw [directed,undirected _ large,asGraph_adj ports_symm,ports_iff]

end Xu.Decision
