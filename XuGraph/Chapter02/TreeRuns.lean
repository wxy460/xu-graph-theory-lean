import XuGraph.Chapter02.PrimTrace
import XuGraph.Chapter02.Kruskal
import XuGraph.Chapter02.TreeListing

namespace Xu
open Finset
variable {m n : ℕ}

namespace TreeRuns
variable (D : DGraph (Fin n) (Fin m)) (w : Fin m → ℕ) (r : Fin n)

def primSteps := (List.range (n-1)).filterMap fun k =>
  D.primPick w (List.finRange m) (D.primRun w (List.finRange m) r k).seen

def kruskalSteps := (List.range (n-1)).filterMap fun k =>
  D.lightEdge w (List.finRange m) (D.kruskalRun w (List.finRange m) k).tag

def numbers (k : ℕ) := (List.finRange n).map fun v =>
  D.primNumbers w (List.finRange m) r k v

def labels := (List.range n).map (numbers D w r)

theorem connected (F : List (Fin m)) (sz : F.toFinset.card + 1 = D.order)
    (cover : D.visited r F (n-1) = univ) : D.Connected :=
  D.connected_underlying.mpr (D.underlying.spanning_tree_iff.mp
    ⟨_,D.spanning_check r F _ sz cover⟩)

theorem optimal_prim (c : D.Connected) (T : Finset (Fin m))
    (eq : D.prim w (List.finRange m) r = T) :
    D.underlying.MinimumTree w T :=
  eq ▸ D.prim_correct w _ r List.mem_finRange c

theorem optimal_kruskal (c : D.Connected) (T : Finset (Fin m))
    (eq : D.kruskal w (List.finRange m) = T) :
    D.underlying.MinimumTree w T :=
  eq ▸ D.kruskal_correct w _ List.mem_finRange c

end TreeRuns

namespace Figure219
open TreeRuns

def graph : DGraph (Fin 7) (Fin 12) := ⟨inferInstance,
  ![(0,1),(0,2),(1,3),(3,4),(4,5),(2,6),(1,5),(4,6),(2,3),(1,2),(0,5),(0,6)]⟩

def cost : Fin 12 → ℕ := ![1,2,3,4,5,6,7,8,9,10,15,16]

def result : Finset (Fin 12) := {0,1,2,3,4,5}

theorem connected : graph.Connected :=
  TreeRuns.connected graph 0 [0,1,2,3,4,5] (by decide) (by decide +kernel)

theorem simple : graph.underlying.Simple := by
  unfold UGraph.Simple UGraph.Loop Function.Injective
  decide +kernel

set_option maxHeartbeats 1200000 in
theorem step_order : primSteps graph cost 0 = [0,1,2,3,4,5] ∧
    kruskalSteps graph cost = [0,1,2,3,4,5] := by decide +kernel

set_option maxHeartbeats 3500000 in
theorem label_table : labels graph cost 0 = [
    [0,⊤,⊤,⊤,⊤,⊤,⊤],
    [0,1,2,⊤,⊤,15,16],
    [0,1,2,3,⊤,7,16],
    [0,1,2,3,⊤,7,6],
    [0,1,2,3,4,7,6],
    [0,1,2,3,4,5,6],
    [0,1,2,3,4,5,6]] := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem prim_result : graph.prim cost (List.finRange 12) 0 = result := by decide +kernel

theorem minimum : graph.underlying.MinimumTree cost result ∧ result.sum cost = 21 :=
  ⟨optimal_prim graph cost 0 connected _ prim_result,by decide +kernel⟩

theorem unique : ∀ T, graph.underlying.MinimumTree cost T ↔ T = result := by
  have u := graph.prim_unique cost _ List.mem_finRange connected
    (by unfold Function.Injective;decide +kernel)
  exact fun _ => ⟨fun t => u.unique t minimum.1,fun e => e.symm ▸ minimum.1⟩

end Figure219
end Xu
