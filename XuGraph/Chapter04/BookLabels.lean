import XuGraph.Chapter04.LabelTables
import XuGraph.Chapter01.Decomposition

namespace Xu
open FlowTable Figure41
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

namespace Figure415

def middle : Fin 12 → ℕ := ![6,2,2,3,3,1,1,3,1,4,0,2]
def viaSW : List (Fin 12 × Bool) := [(2,true),(7,true),(10,false)]

theorem feasible : Figure41.network.Valid middle := by decide +kernel

theorem value : N.value (lift middle) = 6 := by
  exact (Figure41.network.value_of (k := 6) (f := middle) (by decide +kernel)).trans
    (by norm_num)

theorem changes :
    viaSW.map (Figure41.network.slack middle) = [2,3,3] ∧
    Marking.amount Figure41.network.limit middle viaSW = 2 ∧
    (∀ i, Marking.revise Figure41.network.limit middle viaSW i = f i) := by decide +kernel

theorem augment :
    ∃ p : N.Route, p.edges = viaSW ∧ N.Shortest (lift middle) p ∧
      N.bottleneck (lift middle) p = 2 ∧ N.augment (lift middle) p = flow := by
  simpa only [Nat.cast_ofNat] using Figure41.network.next feasible
    (by decide +kernel) (by decide +kernel) changes.2.1 changes.2.2

theorem signs :
    ∃ p : N.Route, p.vertices = [0,3,5,7] ∧ N.Incrementing (lift middle) p ∧
      N.forward p = {10} ∧ N.backward p = {2,7} ∧ N.augment (lift middle) p = flow := by
  obtain ⟨p,h,t,_,a⟩ := augment
  refine ⟨p,?_,N.shortest_path t,?_,?_,a⟩
  · rw [N.graph.paired.head_sequence,h]; rfl
  · ext i; simp [CapacityNetwork.forward,h,viaSW]
  · ext i; simp [CapacityNetwork.backward,h,viaSW]

end Figure415

namespace Figure416
open Figure415
abbrev T := Figure41.network

def start : Fin 12 → ℕ := ![4,2,2,1,3,1,1,3,1,2,0,2]
def viaRU : List (Fin 12 × Bool) := [(0,false),(3,false),(9,false)]

theorem feasible : T.Valid start := by decide +kernel

theorem value : N.value (lift start) = 4 := by
  exact (T.value_of (k := 4) (f := start) (by decide +kernel)).trans (by norm_num)

theorem early_exit :
    (T.frame start 0).pending = [0] ∧ (T.frame start 0).pending.tail = [] ∧
    (T.frame start 1).pending = [1,3] ∧ ¬N.Maximum (lift start) := by
  refine ⟨by decide,by decide,by decide +kernel,fun h => ?_⟩
  have i := h.2 _ optimum.1.1
  rw [value,optimum.2.2.1] at i
  norm_num at i

theorem queues :
    [0,1,2,3,4].map (fun k => (T.frame start k).pending) =
      [[0],[1,3],[3,4],[4,5,6],[5,6,2,7]] := by decide +kernel

theorem table :
    T.line start 0 = [(0,.source)] ∧
    T.line start 1 = [(0,.source),(1,.fromArc 0 0 false 3),(3,.fromArc 0 2 true 2)] ∧
    T.line start 3 = T.line start 1 ++
      [(4,.fromArc 1 3 false 2),(5,.fromArc 3 7 true 2),(6,.fromArc 3 8 false 2)] ∧
    T.line start 4 = T.line start 3 ++ [(2,.fromArc 4 5 true 1),(7,.fromArc 4 9 false 2)] := by decide +kernel

def stopAtY :=
  (LabelQueue.examine T.graph.paired (Marking.positive T.limit start) 4
    (T.frame start 3) (9,false)).takeFront 4

theorem book_row :
    (T.frame start 3).pending.head? = some 4 ∧
    (9,false) ∈ T.adj 4 ∧ stopAtY.pending = [5,6,7] ∧
    stopAtY.entries = [0,1,3,4,5,6,7] ∧
    stopAtY.entries.map (fun v => (v,Marking.stamp T.graph T.limit start stopAtY v)) =
      T.line start 3 ++ [(7,.fromArc 4 9 false 2)] ∧
    stopAtY.trace 7 = (T.labels start).trace 7 ∧ (stopAtY.trace 7).reverse = viaRU := by
  decide +kernel

theorem first :
    ∃ p : N.Route, p.edges = viaRU ∧ N.Shortest (lift start) p ∧
      N.bottleneck (lift start) p = 2 ∧ N.augment (lift start) p = lift middle := by
  simpa only [Nat.cast_ofNat] using T.next (g := middle) (k := 2) (l := viaRU) feasible
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem backtrack :
    ∃ p : N.Route, p.edges = (stopAtY.trace 7).reverse ∧ p.vertices = [0,1,4,7] ∧
      N.Incrementing (lift start) p ∧ 3 ∈ stopAtY.entries ∧ 3 ∉ p.vertices := by
  obtain ⟨p,h,j,_⟩ := first
  have r : p.vertices = [0,1,4,7] := by rw [N.graph.paired.head_sequence,h]; rfl
  exact ⟨p,h.trans book_row.2.2.2.2.2.2.symm,r,N.shortest_path j,by decide +kernel,
    by rw [r]; decide⟩

theorem execution :
    T.order start = [([0,1,3,4],[5,6,2,7]),([0,1,3,5],[6,7]),([0,1],[])] ∧
    T.ledger start = [start,middle,f].map (fun g => (List.finRange 12).map g) ∧
    (T.run start).last.marks.entries.toFinset = S := by decide +kernel

theorem two_steps : N.Iterates N.Shortest 2 (lift start) flow := by
  obtain ⟨p,_,a,_,j⟩ := first
  obtain ⟨q,_,b,_,k⟩ := Figure415.augment
  refine .step (p := p) a ?_
  rw [j]
  refine .step (p := q) b ?_
  rw [k]
  exact .done _

end Figure416

namespace Figure417

def wide : FlowTable 6 12 := { Figure41.network with limit := ![7,4,3,3,3,1,3,3,4,5,3,4] }

def improved : Fin 12 → ℕ := ![6,4,0,3,3,1,3,1,1,4,2,4]

theorem extra :
    ∃ p : wide.network.Route, p.edges = [(1,false),(6,false),(11,false)] ∧
      wide.network.Shortest flow p ∧ wide.network.bottleneck flow p = 2 ∧
      wide.network.augment flow p = lift improved := by
  simpa only [Nat.cast_ofNat] using wide.next (f := f) (g := improved) (k := 2)
    (l := [(1,false),(6,false),(11,false)]) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem final :
    wide.ledger f = [f,improved].map (fun g => (List.finRange 12).map g) ∧
    (wide.run f).last.marks.entries.toFinset = S := by decide +kernel

theorem optimum :
    wide.network.Maximum (lift improved) ∧ wide.network.Minimum (wide.cut S side) ∧
      wide.network.value (lift improved) = 10 ∧ wide.network.capacity (wide.cut S side) = 10 := by
  simpa only [Nat.cast_ofNat] using wide.solution (f := improved) (k := 10) (by decide +kernel)
    side (by decide +kernel) (by decide +kernel)

end Figure417
end Xu
