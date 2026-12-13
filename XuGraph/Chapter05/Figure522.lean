import XuGraph.Chapter05.EulerList
import XuGraph.Chapter05.Figure521
import XuGraph.Chapter05.OneTree

namespace Xu.Salesman.Figure522
open Finset
abbrev I := Fin 6
abbrev E := Fin 15

def distance : I → I → ℕ :=
  ![![0,2,2,4,1,1],
    ![2,0,1,3,2,3],
    ![2,1,0,4,3,3],
    ![4,3,4,0,4,3],
    ![1,2,3,4,0,2],
    ![1,3,3,3,2,0]]

def complete : DGraph I E :=
  ⟨inferInstance,![(0,4),(0,5),(4,1),(1,2),(1,3),(0,1),(0,2),(0,3),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]⟩

def price := prices complete distance
def tree : Finset E := {0,1,2,3,4}
def pairs : List (I × I) := [(1,2),(3,5)]
def order : List I := [4,1,2,3,5]

def graph : DGraph I (Fin 9) :=
  ⟨inferInstance,![(0,5),(0,4),(0,1),(0,2),(5,3),(4,3),(4,1),(1,3),(1,2)]⟩

def weight : Fin 9 → ℕ := ![1,1,2,2,3,4,2,3,1]
def linked : I → I → Bool :=
  ![![false,true,true,false,true,true],
    ![true,false,true,true,true,false],
    ![true,true,false,false,false,false],
    ![false,true,false,false,true,true],
    ![true,true,false,true,false,false],
    ![true,false,false,true,false,false]]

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

theorem odd_vertices : oddSet complete.underlying tree = ([1,2,3,5] : List I).toFinset := by
  ext i
  revert i
  decide +kernel

theorem matching : BestPairs distance (oddSet complete.underlying tree) pairs :=
  check_pairs (even_set _ _) (by decide +kernel) odd_vertices.symm (by decide +kernel)

theorem matching_cost : pairCost distance pairs = 4 := by decide +kernel

theorem closure : Closure graph.underlying weight distance :=
  check_closure graph metric (by decide +kernel) (by decide +kernel)

theorem linked_iff : ∀ i j, linked i j ↔ graph.underlying.Adj i j := by
  unfold UGraph.Adj
  decide +kernel

theorem prim_order : TreeRuns.primSteps complete price 0 = [0,1,2,3,4] := by decide +kernel

def euler : (augment complete.underlying tree pairs).Walk 0 0 :=
  .cons (y := 4) (.inl ⟨0,by decide⟩) (by decide) (
    .cons (y := 1) (.inl ⟨2,by decide⟩) (by decide) (
    .cons (y := 2) (.inl ⟨3,by decide⟩) (by decide) (
    .cons (y := 1) (.inr ⟨0,by decide⟩) (by decide) (
    .cons (y := 3) (.inl ⟨4,by decide⟩) (by decide) (
    .cons (y := 5) (.inr ⟨1,by decide⟩) (by decide) (
    .cons (y := 0) (.inl ⟨1,by decide⟩) (by decide) (.nil _)))))))

theorem all_edges : euler.Euler := by
  exact euler_of_list (G := complete.underlying) (T := tree) (M := pairs)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem euler_cost : euler.pathWeight
    (Sum.elim (fun e : tree => price e.val) (pairWeight distance pairs)) = 12 := by
  exact (augment_cost (G := complete.underlying) (T := tree) (M := pairs)
    all_edges price distance).trans (by rw [tree_cost,matching_cost])

theorem result : Christofides complete.underlying price distance 0 order ∧
    via distance 0 order 0 = 12 :=
  ⟨⟨tree,pairs,minimum,matching,euler,all_edges,by decide +kernel⟩,by decide +kernel⟩

theorem hamilton : ∃ p : complete.underlying.Walk 0 0,
    p.HamiltonCycle ∧ p.interior = order ∧ p.pathWeight price = 12 := by
  obtain ⟨p,u,h,t⟩ := result.1.hamilton (by decide) full_graph length_matches
  exact ⟨p,u,h,t.trans result.2⟩

def optimal : List I := [4,1,2,3,5]

theorem exact_tour : BestTour distance 0 optimal ∧ via distance 0 optimal 0 = 12 :=
  ⟨solved (by decide +kernel),by decide +kernel⟩

def optimalOrders := (itineraries (0 : I)).filter fun l =>
  decide (via distance 0 l 0 = 12)

theorem optimal_iff (l : List I) : l ∈ optimalOrders ↔ BestTour distance 0 l := by
  rw [optimalOrders,List.mem_filter,itinerary_iff,decide_eq_true_eq,← exact_tour.2]
  constructor
  · rintro ⟨s,t⟩
    exact ⟨s,fun i r u => t.trans_le (exact_tour.1.2 _ _ u)⟩
  intro h
  exact ⟨h.1,(h.2 _ _ exact_tour.1.1).antisymm (exact_tour.1.2 _ _ h.1)⟩

theorem optimal_count : optimalOrders.Nodup ∧ optimalOrders.length = 6 := by decide +kernel

def expanded : graph.underlying.Walk 0 0 :=
  .cons (y := 4) 1 (by decide) (
    .cons (y := 1) 6 (by decide) (
    .cons (y := 2) 8 (by decide) (
    .cons (y := 1) 8 (by decide) (
    .cons (y := 3) 7 (by decide) (
    .cons (y := 5) 4 (by decide) (
    .cons (y := 0) 0 (by decide) (.nil _)))))))

theorem route : Route expanded ∧ (0 :: (order ++ [0])).Sublist expanded.vertices ∧
    expanded.pathWeight weight = via distance 0 order 0 := by
  unfold Route
  decide +kernel

theorem minimum_route : Problem graph.underlying weight 12 :=
  optimal_route closure exact_tour.1 exact_tour.2

def circuit : List I := [2,1,4,3,5]

theorem only_cycle (l : List I) :
    Visits 0 l ∧ Admissible graph.underlying 0 l ↔ l = circuit ∨ l = circuit.reverse := by
  have e : feasibleOrders linked 0 = [circuit,circuit.reverse] := by decide +kernel
  rw [← original_iff linked_iff,e]
  simp

def original : graph.underlying.Walk 0 0 :=
  .cons (y := 2) 3 (by decide) (
    .cons (y := 1) 8 (by decide) (
    .cons (y := 4) 6 (by decide) (
    .cons (y := 3) 5 (by decide) (
    .cons (y := 5) 4 (by decide) (
    .cons (y := 0) 0 (by decide) (.nil _))))))

theorem best_cycle : BestCycle weight original ∧ original.pathWeight weight = 13 := by
  refine ⟨⟨?_,?_⟩,by decide +kernel⟩
  · unfold Chain.HamiltonCycle Chain.IsCycle Chain.Trail
    decide +kernel
  let dist : I → I → ℕ := distance
  have e : Represents graph.underlying weight dist := by
    unfold Represents
    decide +kernel
  intro x q a
  obtain ⟨r,h,g,f⟩ := reroot_admissible dist (cycle_visits (G := graph.underlying) a)
    (cycle_adj a) 0
  rw [e.cost q a.1.1,← f]
  rcases (only_cycle r).mp ⟨h,g⟩ with rfl|rfl <;> decide +kernel

theorem printed_entry : weight 7 = 3 ∧ graph.underlying.ends 7 = s(1,3) ∧
    distance 1 3 = 3 ∧ distance 3 1 = 3 ∧ distance 1 3 ≠ 4 := by decide +kernel

theorem expanded_best : BestRoute weight expanded := by
  refine ⟨route.1,fun _ _ t => ?_⟩
  exact (route.2.2.trans result.2).trans_le (exact_tour.2.symm.trans_le
    (lower_route closure (fun _ => Nat.zero_le _) exact_tour.1 t))

def embed : Fin 5 → I := ![0,1,3,4,5]
def smaller : DGraph (Fin 5) (Fin 10) :=
  ⟨inferInstance,![(0,3),(0,4),(3,1),(1,2),(0,1),(0,2),(1,4),(2,3),(2,4),(3,4)]⟩
def subCost := prices smaller (fun i j => distance (embed i) (embed j))
def smallTree : Finset (Fin 10) := {0,1,2,3}

theorem small_complete : smaller.underlying.Complete :=
  check_complete (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem small_minimum : smaller.underlying.MinimumTree subCost smallTree ∧
    smallTree.sum subCost = 7 :=
  ⟨TreeRuns.optimal_prim smaller subCost 0
    (smaller.connected_underlying.mpr (connected_complete small_complete)) smallTree
    (by decide +kernel),by decide +kernel⟩

theorem bounds (x : I) (l : List I) (h : BestTour distance x l) :
    10 ≤ via distance x l x ∧ via distance x l x ≤ 12 := by
  have k : Represents smaller.underlying subCost (fun i j => distance (embed i) (embed j)) :=
    price_edges smaller fun i j => metric.symm _ _
  have v := one_tree (d := distance) (f := embed) (x := 2) (b := 3) (by decide)
    (by unfold Function.Injective;decide +kernel) (by decide +kernel) small_complete
    k small_minimum.1 (by decide +kernel) h.1
  rw [small_minimum.2] at v
  exact ⟨v,(h.2 _ _ result.1.visits).trans_eq result.2⟩

end Xu.Salesman.Figure522
