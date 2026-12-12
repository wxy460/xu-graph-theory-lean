import XuGraph.Chapter02.ShortestExamples
import XuGraph.Chapter02.TreeRuns
import XuGraph.Chapter02.UndirectedDistances

namespace Xu
open Finset PathRuns
namespace Fares

def graph : DGraph (Fin 6) (Fin 24) :=
  ⟨inferInstance,fun i => ([(0,1),(0,3),(0,4),(0,5),(1,2),(1,3),(1,5),(2,3),(2,4),(3,4),(3,5),(4,5),
    (1,0),(3,0),(4,0),(5,0),(2,1),(3,1),(5,1),(3,2),(4,2),(4,3),(5,3),(5,4)] : List (Fin 6 × Fin 6)).get i⟩

def cost : Fin 24 → ℕ := fun i => ([50,40,25,10,15,20,25,10,20,10,25,55,50,40,25,10,15,20,25,10,20,10,25,55] : List ℕ).get i

def fares : Fin 6 → Fin 6 → ℕ :=
  ![![0,35,45,35,25,10],![35,0,15,20,30,25],![45,15,0,10,20,35],
    ![35,20,10,0,10,25],![25,30,20,10,0,35],![10,25,35,25,35,0]]

set_option maxHeartbeats 8000000 in
theorem rows : ∀ x y, graph.distanceRow cost (List.finRange 24) x y = ↑(fares x y) := by
  decide +kernel

theorem all_routes (x) : graph.ShortestOutTree cost x (chosen graph cost x) (fares x) :=
  tree graph cost x _ (rows x)

theorem fare_table : graph.IsDistanceMatrix cost (Matrix.of fun x y => ↑(fares x y)) :=
  matrix graph cost _ rows

end Fares

namespace Figure223
open Figure219

def tree := graph.underlying.onEdges result

def treeRoute : tree.Walk 0 5 :=
  .cons ⟨0,by decide⟩ (y := 1) rfl
    (.cons ⟨2,by decide⟩ (y := 3) rfl (.cons ⟨3,by decide⟩ (y := 4) rfl
    (.cons ⟨4,by decide⟩ rfl (.nil _))))

def route : graph.Walk 0 5 :=
  .cons 0 (y := 1) rfl (.cons 2 (y := 3) rfl (.cons 3 (y := 4) rfl (.cons 4 rfl (.nil _))))

def shortcut : graph.Walk 0 5 := .cons 0 (y := 1) rfl (.cons 6 rfl (.nil _))

theorem in_minimum (p : tree.Walk 0 5) (t : p.Path) :
    p.pathWeight (fun e => cost e.val) = 13 := by
  have u : treeRoute.Path := by
    apply Chain.simple_path (ends := tree.ends) (fun _ _ _ h => h)
    unfold Chain.Simple treeRoute
    decide
  rw [tree.forest_unique minimum.1.1.2 p treeRoute t.1 u.1]
  rfl

theorem shorter : route.Path ∧ route.pathWeight cost = 13 ∧ shortcut.Path ∧
    shortcut.pathWeight cost = 8 ∧ ¬route.WeightedShortest cost := by
  refine ⟨?_,rfl,?_,rfl,fun h => (by decide : ¬(13 : ℕ) ≤ 8) (h.2 shortcut)⟩
  · apply Chain.simple_path (ends := graph.underlying.ends) (fun _ _ _ h => h)
    unfold Chain.Simple route
    decide
  apply Chain.simple_path (ends := graph.underlying.ends) (fun _ _ _ h => h)
  unfold Chain.Simple shortcut
  decide

def edges := (List.finRange 12).flatMap fun i => [(i,false),(i,true)]
def distances : Fin 7 → ℕ := ![0,1,2,4,8,8,8]
def best := (graph.paired.shortestRun (cost ∘ Prod.fst) edges 0).tree.chosen.image Prod.fst

set_option maxHeartbeats 5000000 in
theorem shortest_tree : graph.underlying.ShortestTree cost 0 best distances := by
  have all : ∀ e, e ∈ edges := by decide +kernel
  exact graph.forget_shortest cost (fun _ => Nat.zero_le _) (graph.paired.complete_row
    (cost ∘ Prod.fst) edges all (fun _ => Nat.zero_le _) 0 distances (by decide +kernel))

theorem shortcut_minimal : shortcut.WeightedShortest cost := by
  obtain ⟨p,g,_,e⟩ := shortest_tree.2 5
  exact ⟨shorter.2.2.1,fun q =>
    (show shortcut.pathWeight cost = distances 5 from rfl).le.trans (e.ge.trans (g.2 q))⟩

end Figure223
end Xu
