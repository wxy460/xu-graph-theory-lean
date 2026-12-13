import XuGraph.Chapter04.RealizeParameters

namespace Xu.Parameters
open scoped Classical
variable {n d k l : ℕ}

theorem minimum_threshold {V E : Type*} (G : UGraph V E) [Fintype V] [Fintype E]
    [DecidableEq V] (s : G.Simple) (p : 1 ≤ k) (b : k ≤ G.order - 1)
    (m : (G.order + k - 1) / 2 ≤ G.minDegree) : G.KConnected k :=
  G.vertex_by_min s b (by omega)

theorem sharp_vertex (p : 1 ≤ k) (b : k ≤ n - 1) :
    ∃ l, Realized n ((n+k-3)/2) (k-1) l := by
  by_cases e : k = 1
  · exact ⟨0,realize (by unfold Possible;omega)⟩
  exact ⟨(n+k-3)/2,realize (by unfold Possible;omega)⟩

theorem printed_sharp_iff (p : 1 ≤ k) (b : k ≤ n - 1) :
    (∃ i l, Realized n ((n+k-2)/2) i l ∧ i < k) ↔ (n+k) % 2 = 1 := by
  constructor
  · rintro ⟨i,l,r,u⟩
    have a := necessary r
    unfold Possible at a
    omega
  intro h
  obtain ⟨v,t⟩ := sharp_vertex p b
  exact ⟨_,v,by rw [show (n+k-2)/2 = (n+k-3)/2 by omega];exact t,by omega⟩

theorem sharp_dense (m : 4 ≤ n) :
    ∃ l, Realized n (n-3) (n-4) l ∧ n-4 < n-3 := by
  by_cases e : n = 4
  · exact ⟨0,realize (by unfold Possible;omega),by omega⟩
  exact ⟨n-3,realize (by unfold Possible;omega),by omega⟩

theorem sharp_edge (m : 4 ≤ n) : Realized n (n/2-1) 0 0 ∧ 0 < n/2-1 :=
  ⟨realize (by unfold Possible;omega),by omega⟩

theorem sharp_edge_connected (m : 6 ≤ n) : Realized n (n/2-1) 1 1 ∧ 1 < n/2-1 :=
  ⟨realize (by unfold Possible;omega),by omega⟩

theorem directed_triple (pos : 1 ≤ k) (a : k ≤ l) (c : l ≤ d) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq V) (D : DGraph V E),
      D.Simple ∧ D.order = 2*d+2 ∧ D.minDegree = d ∧ D.vertexConnectivity = k ∧ D.edgeConnectivity = l := by
  let G := (sparse d d k l).graph
  obtain ⟨m,i,j⟩ := sparse_values a c le_rfl (by omega)
  refine ⟨_,_,inferInstance,inferInstance,inferInstance,G.symmetric,G.symmetric_simple (Links.simple _),
    ?_,G.symmetric_min.trans m,G.symmetric_vertex.trans i,G.symmetric_edge.trans j⟩
  change G.order = _
  rw [Links.order]
  omega

end Xu.Parameters
