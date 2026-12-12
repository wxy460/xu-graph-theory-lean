import XuGraph.Chapter03.GridHull

namespace Xu.UGraph.Diamond
open Set
set_option maxHeartbeats 800000

def quad : Fin 4 → Grid.Point := ![(28,126),(292,126),(160,24),(160,228)]
def tri : Fin 4 → Grid.Point := ![(28,228),(160,152),(160,24),(292,228)]

theorem quad_ok : Grid.test ends quad := by decide +kernel
theorem tri_ok : Grid.test ends tri := by decide +kernel

theorem quad_boundary (e : Fin 5) :
    e ∈ (Grid.drawing quad_ok).boundary (Grid.drawing quad_ok).exterior ↔ e ∈ rim := by
  have k : ∀ d ∈ rim, Grid.Hull ends quad d := by decide +kernel
  exact (Grid.drawing quad_ok).boundary_exact simple.1 block.robust ham.1
    (fun i a => Grid.hull_edge quad_ok (k i a)) e

theorem tri_boundary (e : Fin 5) :
    e ∈ (Grid.drawing tri_ok).boundary (Grid.drawing tri_ok).exterior ↔ e ∈ face := by
  have k : ∀ d ∈ face, Grid.Hull ends tri d := by decide +kernel
  exact (Grid.drawing tri_ok).boundary_exact simple.1 block.robust triangle.1
    (fun i a => Grid.hull_edge tri_ok (k i a)) e

theorem omitted : ¬(Grid.drawing tri_ok).touches (Grid.drawing tri_ok).exterior 1 := by
  intro h
  obtain ⟨e,i,j⟩ := (Grid.drawing tri_ok).edge_at_touch h
    (by decide : (1 : Fin 4) ≠ 2) ⟨1,Sym2.eq_swap⟩
  have a : ∀ v ∈ face, (1 : Fin 4) ∉ graph.ends v := by decide +kernel
  exact a e ((tri_boundary e).mp i) j

end Xu.UGraph.Diamond
