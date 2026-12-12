import XuGraph.Chapter02.ShortestExamples
import XuGraph.Chapter02.InwardBounds

namespace Xu.RouteExercise
open Finset PathRuns

def graph : DGraph (Fin 11) (Fin 22) := ⟨inferInstance,
  fun i => ([(0,1),(0,2),(0,3),(2,1),(3,2),(4,1),(2,4),(2,5),(2,6),(6,3),(5,4),
    (6,5),(4,7),(8,4),(8,5),(6,8),(6,9),(7,8),(8,9),(10,7),(8,10),(9,10)] : List (Fin 11 × Fin 11)).get i⟩

def cost : Fin 22 → ℕ := fun i => ([2,8,1,6,7,1,5,1,2,9,3,4,2,9,6,3,1,7,1,9,2,4] : List ℕ).get i
def distances : Fin 11 → ℕ := ![0,2,8,1,12,9,10,14,13,11,15]
def result : Finset (Fin 22) := {2,0,1,7,8,16,10,15,12,20}

theorem simple : graph.Simple := by
  unfold DGraph.Simple DGraph.Loop Function.Injective
  decide +kernel

set_option maxHeartbeats 6000000 in
theorem shortest : graph.ShortestOutTree cost 0 result distances := by
  have eq : chosen graph cost 0 = result := by decide +kernel
  rw [← eq]
  exact tree graph cost 0 distances (by decide +kernel)

theorem no_incoming : ∀ e, graph.head e ≠ 0 := by decide +kernel

theorem only_root {r : Fin 11} {F : Finset (Fin 22)} (t : graph.SpanningInTree r F) :
    r = 1 := by
  by_contra ne
  obtain ⟨e,_,h⟩ := graph.inward_leaves t {1} ne ⟨1,rfl⟩
  exact (by decide +kernel : ∀ i, graph.tail i ≠ 1) e h.1

theorem no_inward : (¬ ∃ F, graph.SpanningInTree 0 F) ∧
    graph.minimumInward cost (List.finRange 22) 0 = none := by
  have z : ¬ ∃ F, graph.SpanningInTree 0 F := by
    rintro ⟨F,t⟩
    exact (by decide : (0 : Fin 11) ≠ 1) (only_root t)
  exact ⟨z,(graph.minimum_inward_none cost _ 0 List.mem_finRange).mpr z⟩

def incoming : Finset (Fin 22) := {2,7,4,5,10,16,17,14,21,19}
def heights : Fin 11 → ℕ := ![5,0,3,4,1,2,7,4,3,6,5]
def prices : Fin 11 → ℕ := ![1,0,1,7,1,3,1,7,1,4,9]

theorem minimum : graph.MinimumInTree cost 1 incoming ∧ incoming.sum cost = 40 := by
  have t : graph.SpanningInTree 1 incoming :=
    graph.inward_from_rank heights (by decide +kernel) (by decide +kernel)
  have total : incoming.sum cost = 40 := by decide +kernel
  refine ⟨⟨t,fun F h => ?_⟩,total⟩
  rw [total,show 40 = (∑ v, prices v) + 5 by decide +kernel]
  exact graph.inward_bound cost prices {7,8,9,10} 5 rfl (by decide) (by simp) (by decide +kernel) h

def inwardDistances : Fin 11 → ℕ := ![2,0,5,12,1,4,8,17,10,30,26]
def toward : Finset (Fin 22) := {5,0,10,7,11,13,4,17,19,21}

set_option maxHeartbeats 6000000 in
theorem shortest_inward : graph.ShortestInTree cost 1 toward inwardDistances ∧
    toward.sum cost = 47 ∧ ¬ graph.MinimumInTree cost 1 toward := by
  have eq : chosen graph.reverse cost 1 = toward := by decide +kernel
  have t := tree graph.reverse cost 1 inwardDistances (by decide +kernel)
  rw [eq] at t
  exact ⟨graph.inward_of_reverse cost t,by decide +kernel,fun h =>
    (by decide +kernel : ¬toward.sum cost ≤ incoming.sum cost) (h.2 _ minimum.1.1)⟩

end Xu.RouteExercise
