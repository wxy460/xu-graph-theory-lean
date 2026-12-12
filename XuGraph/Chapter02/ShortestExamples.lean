import XuGraph.Chapter02.DistanceTable

namespace Xu
open Finset
variable {n m : ℕ}

namespace PathRuns
variable (D : DGraph (Fin n) (Fin m)) (cost : Fin m → ℕ) (root : Fin n)

def selections := (List.range (n-1)).filterMap fun k =>
  D.shortestPick cost (List.finRange m) (D.dijkstra cost (List.finRange m) root k)

def table := (List.range n).map fun k =>
  (List.finRange n).map (D.mooreLabels cost (List.finRange m) root k)

def chosen := (D.shortestRun cost (List.finRange m) root).tree.chosen

theorem tree (d : Fin n → ℕ) (h : ∀ v, D.distanceRow cost (List.finRange m) root v = ↑(d v)) :
    D.ShortestOutTree cost root (chosen D cost root) d :=
  D.complete_row cost (List.finRange m) List.mem_finRange (fun _ => Nat.zero_le _) root d h

theorem matrix (d : Fin n → Fin n → ℕ)
    (h : ∀ x y, D.distanceRow cost (List.finRange m) x y = ↑(d x y)) :
    D.IsDistanceMatrix cost (Matrix.of fun x y => ↑(d x y)) := by
  have eq : D.shortestMatrix cost (List.finRange m) = Matrix.of fun x y => ↑(d x y) :=
    funext fun x => funext (h x)
  exact eq ▸ D.matrix_correct cost (List.finRange m) List.mem_finRange (fun _ => Nat.zero_le _)

end PathRuns

namespace Figure224
open PathRuns

def graph : DGraph (Fin 6) (Fin 10) := ⟨inferInstance,
  ![(0,1),(0,2),(2,1),(2,4),(2,5),(4,1),(4,3),(1,5),(1,3),(5,4)]⟩
def cost : Fin 10 → ℕ := ![7,1,5,2,7,2,5,1,4,3]
def distances : Fin 6 → ℕ := ![0,5,1,8,3,6]
def result : Finset (Fin 10) := {1,3,5,7,6}

set_option maxHeartbeats 2000000 in
theorem steps : selections graph cost 0 = [1,3,5,7,6] ∧ chosen graph cost 0 = result := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem labels : table graph cost 0 = [
    [0,⊤,⊤,⊤,⊤,⊤],
    [0,7,1,⊤,⊤,⊤],
    [0,6,1,⊤,3,8],
    [0,5,1,8,3,8],
    [0,5,1,8,3,6],
    [0,5,1,8,3,6]] := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem third_step :
    let seen := fun k => (graph.dijkstra cost (List.finRange 10) 0 k).tree.seen
    seen 2 = {0,2,4} ∧ seen 3 ≠ insert 2 (seen 2) ∧ seen 3 = insert 1 (seen 2) := by
  decide +kernel

set_option maxHeartbeats 3000000 in
theorem shortest : graph.ShortestOutTree cost 0 result distances := by
  rw [← steps.2]
  exact tree graph cost 0 distances (by decide +kernel)

end Figure224

namespace Figure228
open PathRuns

def graph : DGraph (Fin 6) (Fin 12) := ⟨inferInstance,
  ![(0,3),(0,1),(1,3),(1,2),(1,4),(2,3),(2,5),(3,4),(3,5),(3,0),(5,3),(4,2)]⟩
def cost : Fin 12 → ℕ := ![7,1,5,2,7,2,5,1,4,8,9,3]
def distances : Fin 6 → Fin 6 → ℕ :=
  ![![0,1,3,5,6,8],![12,0,2,4,5,7],![10,11,0,2,3,5],
    ![8,9,4,0,1,4],![13,14,3,5,0,8],![17,18,13,9,10,0]]

set_option maxHeartbeats 6000000 in
theorem rows : ∀ x y, graph.distanceRow cost (List.finRange 12) x y = ↑(distances x y) := by
  decide +kernel

theorem all_trees (x) : graph.ShortestOutTree cost x (chosen graph cost x) (distances x) :=
  tree graph cost x _ (rows x)

theorem distance_matrix : graph.IsDistanceMatrix cost (Matrix.of fun x y => ↑(distances x y)) :=
  matrix graph cost _ rows

def bypass : graph.DirectedWalk 1 4 :=
  .cons 3 (y := 2) rfl (.cons 5 (y := 3) rfl (.cons 7 rfl (.nil _)))

theorem entry_correction : graph.HasDistance cost 1 4 5 ∧ ¬graph.HasDistance cost 1 4 7 ∧
    bypass.WeightedShortest cost ∧ bypass.pathWeight cost = 5 ∧ cost 4 = 7 := by
  have t : graph.HasDistance cost 1 4 5 := ((distance_matrix 1 4).2 5).mp rfl
  refine ⟨t,fun h => (by decide : (5 : ℕ) ≠ 7) (graph.has_distance_unique cost t h),
    ⟨bypass.simple_path graph.compatible ?_,?_⟩,rfl,rfl⟩
  · unfold Chain.Simple bypass
    decide
  obtain ⟨p,h,eq⟩ := t
  exact fun q => (show bypass.pathWeight cost = 5 from rfl).le.trans
    (eq.ge.trans (h.2 q))

theorem diameter : graph.WeightedDiameter cost 18 := by
  refine ⟨_,distance_matrix,⟨(5,1),rfl⟩,?_⟩
  rintro _ ⟨⟨x,y⟩,rfl⟩
  exact WithTop.coe_le_coe.mpr ((by decide : ∀ i j, distances i j ≤ 18) x y)

end Figure228
end Xu
