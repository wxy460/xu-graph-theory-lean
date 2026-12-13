import XuGraph.Chapter05.EulerList
import XuGraph.Chapter05.Figure521
import XuGraph.Chapter05.OneTree

namespace Xu.Salesman.Exercise551
open Finset
abbrev I := Fin 6
abbrev E := Fin 15

def distance : I → I → ℕ :=
  ![![0,1,3,2,4,1],
    ![1,0,2,3,3,2],
    ![3,2,0,5,5,3],
    ![2,3,5,0,2,3],
    ![4,3,5,2,0,5],
    ![1,2,3,3,5,0]]

def complete : DGraph I E :=
  ⟨inferInstance,![(0,1),(0,5),(0,3),(1,2),(3,4),(0,2),(0,4),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,5),(4,5)]⟩

def price := prices complete distance
def tree : Finset E := {0,1,2,3,4}
def pairs : List (I × I) := [(0,5),(2,4)]
def order : List I := [1,2,4,3,5]

def graph : DGraph I (Fin 9) :=
  ⟨inferInstance,![(0,5),(0,1),(0,3),(1,4),(1,2),(1,3),(2,5),(3,4),(3,5)]⟩

def weight : Fin 9 → ℕ := ![1,1,2,3,2,4,3,2,5]
def linked : I → I → Bool :=
  ![![false,true,false,true,false,true],
    ![true,false,true,true,true,false],
    ![false,true,false,false,false,true],
    ![true,true,false,false,true,true],
    ![false,true,false,true,false,false],
    ![true,false,true,true,false,false]]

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

theorem tree_cost : tree.sum price = 8 := by decide +kernel

theorem odd_vertices : oddSet complete.underlying tree = ([0,5,2,4] : List I).toFinset := by
  ext i
  revert i
  decide +kernel

theorem matching : BestPairs distance (oddSet complete.underlying tree) pairs :=
  check_pairs (even_set _ _) (by decide +kernel) odd_vertices.symm (by decide +kernel)

theorem matching_cost : pairCost distance pairs = 6 := by decide +kernel

theorem closure : Closure graph.underlying weight distance :=
  check_closure graph metric (by decide +kernel) (by decide +kernel)

theorem linked_iff : ∀ i j, linked i j ↔ graph.underlying.Adj i j := by
  unfold UGraph.Adj
  decide +kernel

theorem prim_order : TreeRuns.primSteps complete price 0 = [0,1,2,3,4] := by decide +kernel

def euler : (augment complete.underlying tree pairs).Walk 0 0 :=
  .cons (y := 1) (.inl ⟨0,by decide⟩) (by decide) (
    .cons (y := 2) (.inl ⟨3,by decide⟩) (by decide) (
    .cons (y := 4) (.inr ⟨1,by decide⟩) (by decide) (
    .cons (y := 3) (.inl ⟨4,by decide⟩) (by decide) (
    .cons (y := 0) (.inl ⟨2,by decide⟩) (by decide) (
    .cons (y := 5) (.inl ⟨1,by decide⟩) (by decide) (
    .cons (y := 0) (.inr ⟨0,by decide⟩) (by decide) (.nil _)))))))

theorem all_edges : euler.Euler := by
  exact euler_of_list (G := complete.underlying) (T := tree) (M := pairs)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem euler_cost : euler.pathWeight
    (Sum.elim (fun e : tree => price e.val) (pairWeight distance pairs)) = 14 := by
  exact (augment_cost (G := complete.underlying) (T := tree) (M := pairs)
    all_edges price distance).trans (by rw [tree_cost,matching_cost])

theorem result : Christofides complete.underlying price distance 0 order ∧
    via distance 0 order 0 = 14 :=
  ⟨⟨tree,pairs,minimum,matching,euler,all_edges,by decide +kernel⟩,by decide +kernel⟩

theorem hamilton : ∃ p : complete.underlying.Walk 0 0,
    p.HamiltonCycle ∧ p.interior = order ∧ p.pathWeight price = 14 := by
  obtain ⟨p,u,h,t⟩ := result.1.hamilton (by decide) full_graph length_matches
  exact ⟨p,u,h,t.trans result.2⟩

def optimal : List I := [3,4,1,2,5]

theorem exact_tour : BestTour distance 0 optimal ∧ via distance 0 optimal 0 = 13 :=
  ⟨solved (by decide +kernel),by decide +kernel⟩

def optimalOrders := (itineraries (0 : I)).filter fun l =>
  decide (via distance 0 l 0 = 13)

theorem optimal_iff (l : List I) : l ∈ optimalOrders ↔ BestTour distance 0 l := by
  rw [optimalOrders,List.mem_filter,itinerary_iff,decide_eq_true_eq,← exact_tour.2]
  constructor
  · rintro ⟨s,t⟩
    exact ⟨s,fun i r u => t.trans_le (exact_tour.1.2 _ _ u)⟩
  intro h
  exact ⟨h.1,(h.2 _ _ exact_tour.1.1).antisymm (exact_tour.1.2 _ _ h.1)⟩

theorem optimal_count : optimalOrders.Nodup ∧ optimalOrders.length = 2 := by decide +kernel

def expanded : graph.underlying.Walk 0 0 :=
  .cons (y := 1) 1 (by decide) (
    .cons (y := 2) 4 (by decide) (
    .cons (y := 1) 4 (by decide) (
    .cons (y := 4) 3 (by decide) (
    .cons (y := 3) 7 (by decide) (
    .cons (y := 0) 2 (by decide) (
    .cons (y := 5) 0 (by decide) (
    .cons (y := 0) 0 (by decide) (.nil _))))))))

theorem route : Route expanded ∧ (0 :: (order ++ [0])).Sublist expanded.vertices ∧
    expanded.pathWeight weight = via distance 0 order 0 := by
  unfold Route
  decide +kernel

theorem minimum_route : Problem graph.underlying weight 13 :=
  optimal_route closure exact_tour.1 exact_tour.2

def circuit : List I := [3,4,1,2,5]

theorem only_cycle (l : List I) :
    Visits 0 l ∧ Admissible graph.underlying 0 l ↔ l = circuit ∨ l = circuit.reverse := by
  have e : feasibleOrders linked 0 = [circuit,circuit.reverse] := by decide +kernel
  rw [← original_iff linked_iff,e]
  simp

def original : graph.underlying.Walk 0 0 :=
  .cons (y := 3) 2 (by decide) (
    .cons (y := 4) 7 (by decide) (
    .cons (y := 1) 3 (by decide) (
    .cons (y := 2) 4 (by decide) (
    .cons (y := 5) 6 (by decide) (
    .cons (y := 0) 0 (by decide) (.nil _))))))

theorem best_cycle : BestCycle weight original ∧ original.pathWeight weight = 13 := by
  refine ⟨⟨?_,?_⟩,by decide +kernel⟩
  · unfold Chain.HamiltonCycle Chain.IsCycle Chain.Trail
    decide +kernel
  let dist : I → I → ℕ :=
    ![![0,1,0,2,0,1],
      ![1,0,2,4,3,0],
      ![0,2,0,0,0,3],
      ![2,4,0,0,2,5],
      ![0,3,0,2,0,0],
      ![1,0,3,5,0,0]]
  have e : Represents graph.underlying weight dist := by
    unfold Represents
    decide +kernel
  intro x q a
  obtain ⟨r,h,g,f⟩ := reroot_admissible dist (cycle_visits (G := graph.underlying) a)
    (cycle_adj a) 0
  rw [e.cost q a.1.1,← f]
  rcases (only_cycle r).mp ⟨h,g⟩ with rfl|rfl <;> decide +kernel

theorem shorter : weight 5 = 4 ∧ distance 1 3 = 3 ∧ weight 8 = 5 ∧ distance 3 5 = 3 ∧
    expanded.pathWeight weight = 14 ∧ BestRoute weight original := by
  refine ⟨by decide,by decide,by decide,by decide,by decide +kernel,best_cycle.1.1.2,fun _ _ t => ?_⟩
  exact (best_cycle.2.trans exact_tour.2.symm).trans_le
    (lower_route closure (fun _ => Nat.zero_le _) exact_tour.1 t)

end Xu.Salesman.Exercise551
