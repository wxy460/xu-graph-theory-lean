import XuGraph.Chapter04.CutValue
import XuGraph.Chapter02.UndirectedDistances

namespace Xu
open scoped Classical
variable {V E : Type*} {x y z : V}

namespace DGraph
variable (D : DGraph V E) (A : E → Prop)

def Via (x y : V) :=
  Relation.ReflTransGen (fun u v => ∃ e, A e ∧ D.ends e = (u,v)) x y

theorem via_walk : D.Via A x y ↔ ∃ p : D.DirectedWalk x y, ∀ e ∈ p.edges, A e := by
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨.nil _,by simp [Chain.edges]⟩
    | head t _ ih =>
      obtain ⟨e,i,g⟩ := t
      obtain ⟨p,h⟩ := ih
      exact ⟨.cons e g p,by simp [Chain.edges,i];exact h⟩
  rintro ⟨p,h⟩
  induction p with
  | nil => exact .refl
  | cons e t p ih =>
    exact Relation.ReflTransGen.head ⟨e,h _ List.mem_cons_self,t⟩
      (ih (fun _ i => h _ (List.mem_cons_of_mem _ i)))

theorem via_simple (m : D.Via A x y) :
    ∃ p : D.DirectedWalk x y, p.Simple ∧ ∀ e ∈ p.edges, A e := by
  obtain ⟨p,h⟩ := (D.via_walk A).mp m
  obtain ⟨q,k,_,t⟩ := p.erase_repetitions
  exact ⟨q,k,fun _ i => h _ (t.subset i)⟩

theorem via_cut : D.Via A x y ↔ ∀ S : Set V, x ∈ S → y ∉ S → ∃ e, A e ∧ D.Leaves S e := by
  constructor
  · intro h S i j
    by_contra k
    apply j
    clear j
    induction h with
    | refl => exact i
    | tail _ t ih =>
      obtain ⟨e,a,b⟩ := t
      by_contra p
      exact k ⟨e,a,by simp [Leaves,tail,head,b,ih,p]⟩
  intro h
  by_contra k
  obtain ⟨e,i,a,b⟩ := h {z | D.Via A x z} Relation.ReflTransGen.refl k
  exact b (Relation.ReflTransGen.tail a ⟨e,i,rfl⟩)

theorem via_support [Fintype E] :
    D.Via A x y ↔ (D.onEdges (Finset.univ.filter A)).Reaches x y :=
  ⟨Relation.ReflTransGen.mono (fun _ _ ⟨e,a,b⟩ => ⟨⟨e,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,a⟩⟩,b⟩),Relation.ReflTransGen.mono (fun _ _ ⟨e,b⟩ =>
    ⟨e.val,(Finset.mem_filter.mp e.property).2,b⟩)⟩

theorem paired_underlying (e : E × Bool) :
    D.paired.underlying.ends e = D.underlying.ends e.1 := by
  obtain ⟨e,b⟩ := e
  cases b
  · rfl
  exact Sym2.eq_swap

theorem paired_simple (p : D.paired.DirectedWalk x y) (h : p.Simple) :
    (p.edges.map Prod.fst).Nodup := by
  induction p with
  | nil => simp [Chain.edges]
  | cons e t q ih =>
    obtain ⟨u,v⟩ := List.nodup_cons.mp h
    rw [Chain.edges,List.map_cons,List.nodup_cons]
    refine ⟨?_,ih v⟩
    intro i
    obtain ⟨d,m,w⟩ := List.mem_map.mp i
    exact u (q.vertex_of_edge D.paired.compatible m (by
      rw [paired_underlying,w,← D.paired_underlying,D.paired.compatible t]
      simp))

end DGraph

namespace CapacityNetwork
variable (N : CapacityNetwork V E)

noncomputable def residual (f : E → ℝ) (a : E × Bool) :=
  if a.2 then f a.1 else N.weight a.1 - f a.1

def Reachable (f : E → ℝ) := {v | N.graph.paired.Via (fun a => 0 < N.residual f a) N.source v}

def Augmenting (f : E → ℝ) (p : N.graph.paired.DirectedWalk N.source N.sink) :=
  p.Simple ∧ ∀ e ∈ p.edges, 0 < N.residual f e

def Augmentable (f : E → ℝ) := ∃ p, N.Augmenting f p

theorem reaches_sink (f : E → ℝ) : N.sink ∈ N.Reachable f ↔ N.Augmentable f :=
  ⟨fun w => N.graph.paired.via_simple _ w,
    fun ⟨p,_,a⟩ => (N.graph.paired.via_walk _).mpr ⟨p,a⟩⟩

theorem source_mem (f : E → ℝ) : N.source ∈ N.Reachable f := Relation.ReflTransGen.refl

def reachableCut (f : E → ℝ) (k : ¬ N.Augmentable f) : N.Cut :=
  ⟨N.Reachable f,N.source_mem f,fun h => k ((N.reaches_sink f).mp h)⟩

theorem no_exit {f : E → ℝ} {a : E × Bool} (h : N.graph.paired.Leaves (N.Reachable f) a) :
    N.residual f a ≤ 0 :=
  le_of_not_gt fun i => h.2 (Relation.ReflTransGen.tail h.1 ⟨a,i,rfl⟩)

theorem reachable_tight {f : E → ℝ} (h : N.Bounded f) : N.Tight f (N.Reachable f) := by
  constructor
  · intro e t
    have k := N.no_exit (a := (e,false)) t
    exact (h e).2.antisymm (sub_nonpos.mp k)
  intro e t
  have k := N.no_exit (a := (e,true)) ⟨t.2,t.1⟩
  exact le_antisymm k (h e).1

theorem residual_cut {f : E → ℝ} (h : N.Bounded f) (a : E × Bool)
    (o : N.graph.paired.Leaves (N.Reachable f) a) : N.residual f a = 0 := by
  apply (N.no_exit o).antisymm
  unfold residual
  split
  · exact (h _).1
  exact sub_nonneg.mpr (h _).2

theorem residual_enter {f : E → ℝ} (h : N.Bounded f) (a : E)
    (o : N.graph.Enters (N.Reachable f) a) :
    N.residual f (a,false) = N.weight a ∧ N.residual f (a,true) = 0 := by
  simp [residual,(N.reachable_tight h).2 a o]

end CapacityNetwork
end Xu
