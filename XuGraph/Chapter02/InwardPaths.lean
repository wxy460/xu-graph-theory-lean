import XuGraph.Chapter02.ShortestTrees

namespace Xu
variable {V E W : Type*} [AddCommMonoid W] [LinearOrder W] {x y : V}

omit [LinearOrder W] in
theorem Chain.reverse_weight {R S : E → V → V → Prop}
    (p : Chain R x y) (f : ∀ ⦃e a b⦄, R e a b → S e b a) (w : E → W) :
    (p.reverseInto f).pathWeight w = p.pathWeight w := by
  simp [pathWeight,reverseInto_edges,List.map_reverse]

theorem Chain.reverse_shortest {R S : E → V → V → Prop}
    (p : Chain R x y) (f : ∀ ⦃e a b⦄, R e a b → S e b a)
    (g : ∀ ⦃e a b⦄, S e a b → R e b a) (w : E → W) (h : p.WeightedShortest w) :
    (p.reverseInto f).WeightedShortest w := by
  constructor
  · rw [Path,Trail,interior,reverseInto_edges,reverseInto_vertices,List.nodup_reverse,
      List.tail_reverse,List.dropLast_reverse,List.nodup_reverse,List.tail_dropLast]
    exact h.1
  intro q
  rw [reverse_weight,← q.reverse_weight g]
  exact h.2 _

namespace DGraph
variable (D : DGraph V E) (w : E → W) {F : Finset E} {d : V → W}

theorem reversed_tree {r : V} : D.reverse.SpanningOutTree r F ↔ D.SpanningInTree r F := by
  have same : (D.onEdges F).reverse.underlying = (D.onEdges F).underlying := by
    unfold underlying
    congr 1
    exact funext fun _ => Sym2.eq_swap
  change (D.onEdges F).reverse.OutTree r ↔ _
  simp only [SpanningInTree,OutTree,InTree,Tree,reverse_reaches,same]

theorem inward_of_reverse {r : V} (t : D.reverse.ShortestOutTree w r F d) :
    D.ShortestInTree w r F d := by
  refine ⟨D.reversed_tree.mp t.1,fun y => ?_⟩
  obtain ⟨p,b,e,h⟩ := t.2 y
  let f : ∀ ⦃a u v⦄, D.reverse.step a u v → D.step a v u :=
    fun _ _ _ g => D.reverse_step.mp g
  refine ⟨p.reverseInto f,p.reverse_shortest f (fun _ _ _ q => D.reverse_step.mpr q) w b,
    ?_,(p.reverse_weight f w).trans h⟩
  simpa only [Chain.reverseInto_edges,List.mem_reverse] using e

def MinimumInTree (r : V) (F : Finset E) :=
  D.SpanningInTree r F ∧ ∀ T, D.SpanningInTree r T → F.sum w ≤ T.sum w

variable [DecidableEq V] [DecidableEq E] [Fintype V] (es : List E) (r : V)

def minimumInward := D.reverse.minimumBranch es r w

theorem minimum_inward_correct (all : ∀ e, e ∈ es) (h : D.minimumInward w es r = some F) :
    D.MinimumInTree w r F := by
  obtain ⟨a,b⟩ := D.reverse.minimum_branch_correct es r w all h
  exact ⟨D.reversed_tree.mp a,fun T c => b _ (D.reversed_tree.mpr c)⟩

theorem minimum_inward_none (all : ∀ e, e ∈ es) :
    D.minimumInward w es r = none ↔ ¬∃ T, D.SpanningInTree r T := by
  simp only [minimumInward,D.reverse.minimum_branch_failure es r w all,
    reverse_reaches,spanning_in_iff]

theorem dijkstra_inward [IsOrderedCancelAddMonoid W] (all : ∀ e, e ∈ es)
    (pos : ∀ e, 0 ≤ w e) (reach : ∀ v, D.Reaches v r) :
    D.ShortestInTree w r (D.reverse.shortestRun w es r).tree.chosen
      (D.reverse.shortestRun w es r).dist :=
  D.inward_of_reverse w (D.reverse.dijkstra_correct w es r all pos
    (fun v => (D.reverse_reaches _ _).mpr (reach v)))

end DGraph
end Xu
