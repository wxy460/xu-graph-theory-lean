import XuGraph.Chapter04.LabellingCost
import XuGraph.Chapter04.LabelValues
import XuGraph.Chapter04.BookFlows

namespace Xu.FlowTable
variable {n m : ℕ} (T : FlowTable n m)

def adj := Marking.lists T.graph (List.finRange m)

theorem covers : LabelQueue.Covers T.graph.paired T.adj := Marking.lists_cover _ (by simp)

def run (f : Fin m → ℕ) := Marking.solve T.graph 0 (sink n) T.adj T.limit f

theorem correct {f : Fin m → ℕ} (h : T.Valid f) : Marking.Correct T.network Nat.cast f (T.run f) :=
  Marking.natural T.network (fun _ => rfl) T.covers (T.valid h).1

def frame (f : Fin m → ℕ) (k : ℕ) :=
  LabelQueue.search T.graph.paired (Marking.positive T.limit f) T.adj
    (fun q => decide (sink n ∈ q.entries)) k (LabelQueue.initial 0)

def passes (f : Fin m → ℕ) := (T.run f).history ++ [(T.run f).last]

def ledger (f : Fin m → ℕ) := (T.passes f).map fun p => (List.finRange m).map p.flow

def order (f : Fin m → ℕ) :=
  (T.passes f).map fun p => (p.marks.scanned,p.marks.pending)

def labels (f : Fin m → ℕ) := T.frame f (n+2)

theorem labels_eq (f : Fin m → ℕ) :
    T.labels f = Marking.labels T.graph 0 (sink n) T.adj T.limit f := by
  simp [labels,frame,Marking.labels,LabelQueue.seek]

def path (f : Fin m → ℕ) := ((T.labels f).trace (sink n)).reverse

def line (f : Fin m → ℕ) (k : ℕ) :=
  let q := T.frame f k
  q.entries.map (fun v => (v,Marking.stamp T.graph T.limit f q v))

theorem value_of {f : Fin m → ℕ} {k : ℕ} (e : T.sent f 0 = k + T.received f 0) :
    T.network.value (lift f) = k := by
  change T.network.net (lift f) 0 = _
  rw [net_lift,e,Nat.cast_add,add_sub_cancel_right]

theorem next {f g : Fin m → ℕ} {l : List (Fin m × Bool)} {k : ℕ}
    (h : T.Valid f) (r : sink n ∈ (T.labels f).entries) (b : T.path f = l)
    (a : Marking.amount T.limit f l = k) (w : ∀ i, Marking.revise T.limit f l i = g i) :
    ∃ p : T.network.Route, p.edges = l ∧ T.network.Shortest (lift f) p ∧
      T.network.bottleneck (lift f) p = k ∧ T.network.augment (lift f) p = lift g := by
  have u : ∀ e, (T.limit e : ℝ) = T.network.weight e := fun _ => rfl
  have v : T.network.Flow ((Nat.cast : ℕ → ℝ) ∘ f) := (T.valid h).1
  have t := T.network.labelling T.covers (Marking.agrees Marking.nat_arithmetic u v.1)
  unfold path at b
  rw [labels_eq] at b r
  obtain ⟨p,s,j,_⟩ := (t.resolve_right (fun z => z.1 r)).2
  have eq : p.edges = l := by
    rw [← show p.edges.reverse = (Marking.labels T.graph 0 (sink n) T.adj T.limit f).trace
      (sink n) from s,List.reverse_reverse] at b
    exact b
  refine ⟨p,eq,j,?_,?_⟩
  · have k' := Marking.amount_cast Marking.nat_arithmetic u v.1 p
    rw [eq,a] at k'
    exact k'.symm
  have k' := Marking.revision_cast Marking.nat_arithmetic u v j.1
  rw [eq,funext w] at k'
  exact k'.symm

end Xu.FlowTable
