import XuGraph.Chapter05.EulerList
import XuGraph.Chapter05.Figure521
import XuGraph.Chapter05.OneTree

namespace Xu.Salesman.Cities
open Finset
abbrev I := Fin 6
abbrev E := Fin 15

def distance : I → I → ℕ :=
  ![![0,56,35,2,51,60],
    ![56,0,21,57,78,70],
    ![35,21,0,36,68,68],
    ![2,57,36,0,51,61],
    ![51,78,68,51,0,13],
    ![60,70,68,61,13,0]]

def complete : DGraph I E :=
  ⟨inferInstance,![(0,3),(0,2),(0,4),(1,2),(4,5),(0,1),(0,5),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5)]⟩

def price := prices complete distance
def tree : Finset E := {0,1,2,3,4}
def pairs : List (I × I) := [(1,5),(3,0)]
def order : List I := [3,2,1,5,4]

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

theorem metric : Distances distance := by constructor <;> decide +kernel

theorem full_graph : complete.underlying.Complete :=
  check_complete (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem length_matches : Represents complete.underlying price distance :=
  price_edges complete metric.symm

theorem prim : complete.prim price (List.finRange 15) 0 = tree := by decide +kernel

theorem minimum : complete.underlying.MinimumTree price tree :=
  TreeRuns.optimal_prim complete price 0
    (complete.connected_underlying.mpr (connected_complete full_graph)) tree prim

theorem tree_cost : tree.sum price = 122 := by decide +kernel

theorem odd_vertices : oddSet complete.underlying tree = ([1,5,3,0] : List I).toFinset := by
  ext i
  revert i
  decide +kernel

theorem matching : BestPairs distance (oddSet complete.underlying tree) pairs :=
  check_pairs (even_set _ _) (by decide +kernel) odd_vertices.symm (by decide +kernel)

theorem matching_cost : pairCost distance pairs = 72 := by decide +kernel

theorem prim_order : TreeRuns.primSteps complete price 0 = [0,1,3,2,4] := by decide +kernel

def euler : (augment complete.underlying tree pairs).Walk 0 0 :=
  .cons (y := 3) (.inl ⟨0,by decide⟩) (by decide) (
    .cons (y := 0) (.inr ⟨1,by decide⟩) (by decide) (
    .cons (y := 2) (.inl ⟨1,by decide⟩) (by decide) (
    .cons (y := 1) (.inl ⟨3,by decide⟩) (by decide) (
    .cons (y := 5) (.inr ⟨0,by decide⟩) (by decide) (
    .cons (y := 4) (.inl ⟨4,by decide⟩) (by decide) (
    .cons (y := 0) (.inl ⟨2,by decide⟩) (by decide) (.nil _)))))))

theorem all_edges : euler.Euler := by
  exact euler_of_list (G := complete.underlying) (T := tree) (M := pairs)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem euler_cost : euler.pathWeight
    (Sum.elim (fun e : tree => price e.val) (pairWeight distance pairs)) = 194 := by
  exact (augment_cost (G := complete.underlying) (T := tree) (M := pairs)
    all_edges price distance).trans (by rw [tree_cost,matching_cost])

theorem result : Christofides complete.underlying price distance 0 order ∧
    via distance 0 order 0 = 193 :=
  ⟨⟨tree,pairs,minimum,matching,euler,all_edges,by decide +kernel⟩,by decide +kernel⟩

theorem hamilton : ∃ p : complete.underlying.Walk 0 0,
    p.HamiltonCycle ∧ p.interior = order ∧ p.pathWeight price = 193 := by
  obtain ⟨p,u,h,t⟩ := result.1.hamilton (by decide) full_graph length_matches
  exact ⟨p,u,h,t.trans result.2⟩

def optimal : List I := [3,4,5,1,2]

theorem exact_tour : BestTour distance 0 optimal ∧ via distance 0 optimal 0 = 192 :=
  ⟨solved (by decide +kernel),by decide +kernel⟩

def optimalOrders := (itineraries (0 : I)).filter fun l =>
  decide (via distance 0 l 0 = 192)

theorem optimal_iff (l : List I) : l ∈ optimalOrders ↔ BestTour distance 0 l := by
  rw [optimalOrders,List.mem_filter,itinerary_iff,decide_eq_true_eq,← exact_tour.2]
  constructor
  · rintro ⟨s,t⟩
    exact ⟨s,fun i r u => t.trans_le (exact_tour.1.2 _ _ u)⟩
  intro h
  exact ⟨h.1,(h.2 _ _ exact_tour.1.1).antisymm (exact_tour.1.2 _ _ h.1)⟩

theorem optimal_count : optimalOrders.Nodup ∧ optimalOrders.length = 2 := by decide +kernel

def other : (augment complete.underlying tree pairs).Walk 0 0 :=
  .cons (y := 3) (.inl ⟨0,by decide⟩) (by decide) (
    .cons (y := 0) (.inr ⟨1,by decide⟩) (by decide) (
    .cons (y := 4) (.inl ⟨2,by decide⟩) (by decide) (
    .cons (y := 5) (.inl ⟨4,by decide⟩) (by decide) (
    .cons (y := 1) (.inr ⟨0,by decide⟩) (by decide) (
    .cons (y := 2) (.inl ⟨3,by decide⟩) (by decide) (
    .cons (y := 0) (.inl ⟨1,by decide⟩) (by decide) (.nil _)))))))

theorem second : Christofides complete.underlying price distance 0 optimal ∧
    via distance 0 optimal 0 < via distance 0 order 0 := by
  refine ⟨⟨tree,pairs,minimum,matching,other,?_,by decide +kernel⟩,by decide +kernel⟩
  exact euler_of_list (G := complete.underlying) (T := tree) (M := pairs)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem best_cycle : ∃ p : complete.underlying.Walk 0 0, BestCycle price p ∧
    p.interior = optimal ∧ p.pathWeight price = 192 := by
  obtain ⟨p,h,r,t⟩ := second.1.hamilton (by decide) full_graph length_matches
  exact ⟨p,length_matches.best_cycle h (r.symm ▸ exact_tour.1),r,t.trans exact_tour.2⟩

end Xu.Salesman.Cities
