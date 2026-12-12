import XuGraph.Chapter02.TreeRuns

namespace Xu.MinimumExercises
open TreeRuns Finset

namespace Left

def graph : DGraph (Fin 7) (Fin 12) := ⟨inferInstance,
  ![(2,6),(3,6),(3,5),(4,5),(2,3),(3,4),(5,6),(0,1),(1,4),(1,3),(0,3),(0,2)]⟩

def cost : Fin 12 → ℕ := ![1,1,2,2,3,3,3,6,6,6,7,8]
def result : Finset (Fin 12) := {0,1,2,3,7,8}
def alternate : Finset (Fin 12) := {0,1,2,3,7,9}

theorem connected : graph.Connected :=
  TreeRuns.connected graph 0 [7,8,3,2,1,0] (by decide) (by decide +kernel)

theorem simple : graph.underlying.Simple := by
  unfold UGraph.Simple UGraph.Loop Function.Injective
  decide +kernel

set_option maxHeartbeats 1500000 in
theorem prim : primSteps graph cost 0 = [7,8,3,2,1,0] ∧
    graph.prim cost (List.finRange 12) 0 = result := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem kruskal : kruskalSteps graph cost = [0,1,2,3,7,8] ∧
    graph.kruskal cost (List.finRange 12) = result := by decide +kernel

theorem minimum : graph.underlying.MinimumTree cost result ∧ result.sum cost = 18 :=
  ⟨optimal_prim _ _ _ connected _ prim.2,by decide +kernel⟩

set_option maxHeartbeats 1500000 in
theorem not_unique : alternate ≠ result ∧ graph.underlying.MinimumTree cost alternate ∧
    alternate.sum cost = 18 := by
  have t := graph.prim_correct cost (List.finRange 12).reverse 0 (by simp) connected
  rw [show graph.prim cost (List.finRange 12).reverse 0 = alternate by decide +kernel] at t
  exact ⟨by decide,t,by decide⟩

end Left

namespace Right

def graph : DGraph (Fin 6) (Fin 10) := ⟨inferInstance,
  ![(0,2),(1,5),(1,4),(2,4),(4,5),(1,3),(1,2),(3,4),(0,1),(2,5)]⟩

def cost : Fin 10 → ℕ := ![1,1,2,2,3,4,5,5,7,7]
def result : Finset (Fin 10) := {0,1,2,3,5}

theorem connected : graph.Connected :=
  TreeRuns.connected graph 0 [0,3,2,1,5] (by decide) (by decide +kernel)

theorem simple : graph.underlying.Simple := by
  unfold UGraph.Simple UGraph.Loop Function.Injective
  decide +kernel

set_option maxHeartbeats 1500000 in
theorem prim : primSteps graph cost 0 = [0,3,2,1,5] ∧
    graph.prim cost (List.finRange 10) 0 = result := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem kruskal : kruskalSteps graph cost = [0,1,2,3,5] ∧
    graph.kruskal cost (List.finRange 10) = result := by decide +kernel

theorem minimum : graph.underlying.MinimumTree cost result ∧ result.sum cost = 10 :=
  ⟨optimal_kruskal _ _ connected _ kruskal.2,by decide +kernel⟩

end Right
end Xu.MinimumExercises
