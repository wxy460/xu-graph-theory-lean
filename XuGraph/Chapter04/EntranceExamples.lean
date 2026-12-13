import XuGraph.Chapter04.EulerSearch

namespace Xu
open Finset
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

namespace Figure421

def D : DGraph (Fin 5) (Fin 15) :=
  ⟨inferInstance,fun i => #v[(4,0),(3,4),(2,3),(0,2),(4,0),(3,4),(2,3),(4,2),
    (3,4),(1,3),(4,1),(3,4),(2,3),(1,2),(0,1)][i]⟩

def tree : Finset (Fin 15) := {11,12,13,14}

theorem rooted : D.SpanningOutTree 0 tree := by
  apply D.by_rank tree 0 Fin.val <;> decide +kernel

def tour := D.eulerSearch tree (List.finRange 15) 0

theorem order : tour = (List.finRange 15).reverse := by decide +kernel

theorem result : ∃ p : D.DirectedWalk 0 0, p.edges = (List.finRange 15).reverse ∧
    p.EulerCircuit := by
  rw [← order]
  exact D.search_correct tree _ (by simp) 0 (by unfold DGraph.Balanced DGraph.BalancedAt
                                                decide +kernel) rooted
end Figure421

namespace Exercise462

def D : DGraph (Fin 5) (Fin 10) :=
  ⟨inferInstance,fun i => #v[(0,1),(1,0),(0,3),(3,4),(4,0),(1,4),(4,2),(3,2),(2,3),(2,1)][i]⟩

def tree : Finset (Fin 10) := {0,2,3,6}

theorem rooted : D.SpanningOutTree 0 tree := by
  apply D.by_rank tree 0 (fun i => #v[0,1,3,1,2][i]) <;> decide +kernel

def tour := D.eulerSearch tree (List.finRange 10) 0

theorem order : tour = [2,3,4,0,5,6,8,7,9,1] := by decide +kernel

theorem result : ∃ p : D.DirectedWalk 0 0, p.edges = [2,3,4,0,5,6,8,7,9,1] ∧
    p.EulerCircuit := by
  rw [← order]
  exact D.search_correct tree _ (by simp) 0 (by unfold DGraph.Balanced DGraph.BalancedAt
                                                decide +kernel) rooted

end Exercise462
end Xu
