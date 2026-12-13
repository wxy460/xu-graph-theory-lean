import XuGraph.Chapter04.BreadthSearch

namespace Xu
open Finset
open scoped Classical
variable {V E : Type*} {x y : V}

namespace DGraph
variable (D : DGraph V E) {d : V → ℕ}

theorem potential_bound (p : D.DirectedWalk x y)
    (h : ∀ a ∈ p.edges, d (D.head a) ≤ d (D.tail a) + 1) :
    d y ≤ d x + p.length := by
  induction p with
  | nil => exact le_rfl
  | @cons x u y a t p ih =>
    have j := h a List.mem_cons_self
    simp only [head,tail,t] at j
    have l := ih (fun i m => h i (List.mem_cons_of_mem _ m))
    rw [Chain.length,Chain.edges,List.length_cons,← Chain.length]
    omega

theorem potential_step (p : D.DirectedWalk x y)
    (h : ∀ a ∈ p.edges, d (D.head a) ≤ d (D.tail a) + 1) {k : ℕ}
    (j : d x + p.length ≤ d y + k) :
    ∀ a ∈ p.edges, d (D.tail a) + 1 ≤ d (D.head a) + k := by
  induction p with
  | nil => simp [Chain.edges]
  | @cons x u y a t p ih =>
    have r := h a List.mem_cons_self
    simp only [head,tail,t] at r
    have q := fun i m => h i (List.mem_cons_of_mem a m)
    have l := D.potential_bound p q
    rw [Chain.length,Chain.edges,List.length_cons,← Chain.length] at j
    intro b m
    rcases List.mem_cons.mp m with rfl|n
    · simp only [head,tail,t]
      omega
    exact ih q (by omega) b n

def outgoing [DecidableEq V] (L : List E) (x : V) := L.filter (fun e => D.tail e == x)

theorem outgoing_covers [DecidableEq V] {L : List E} (h : ∀ e, e ∈ L) :
    LabelQueue.Covers D (D.outgoing L) := by
  intro e
  simp [outgoing,h]

end DGraph

namespace CapacityNetwork
variable (N : CapacityNetwork V E) {f : E → ℝ} {d : V → ℕ}

def Levels (f : E → ℝ) (d : V → ℕ) :=
  d N.source = 0 ∧ ∀ a, 0 < N.residual f a →
    d (N.graph.paired.head a) ≤ d (N.graph.paired.tail a) + 1

def Shortest (f : E → ℝ) (p : N.Route) :=
  N.Augmenting f p ∧ ∀ q, N.Incrementing f q → p.length ≤ q.length

theorem levels_lower (h : N.Levels f d) {p : N.Route} (a : N.Incrementing f p) :
    d N.sink ≤ p.length := by
  simpa only [h.1,zero_add] using N.graph.paired.potential_bound p (d := d)
    (fun i j => h.2 i (a.2 _ j))

theorem shortest_of_levels {p : N.Route} (a : N.Augmenting f p) (h : N.Levels f d)
    (t : d N.sink = p.length) : N.Shortest f p :=
  ⟨a,fun _ b => t ▸ N.levels_lower h b⟩

theorem shortest_path {p : N.Route} (a : N.Shortest f p) : N.Incrementing f p :=
  ⟨N.graph.signed_simple p a.1.1,a.1.2⟩

variable [Fintype V] [DecidableEq V]
  {out : V → List (E × Bool)} {ok : E × Bool → Bool}

def LabelsFor (f : E → ℝ) (ok : E × Bool → Bool) := ∀ a, ok a = true ↔ 0 < N.residual f a

theorem label_found (c : LabelQueue.Covers N.graph.paired out) (k : N.LabelsFor f ok)
    {Q : LabelQueue V (E × Bool)} (h : Q.Valid N.graph.paired ok N.source) (i : N.sink ∈ Q.entries) :
    ∃ p : N.Route, p.edges.reverse = Q.trace N.sink ∧ N.Shortest f p ∧
      ∃ d, N.Levels f d ∧ d N.sink = p.length := by
  obtain ⟨p,s,a,b,_⟩ := h.path _ i
  obtain ⟨d,z,r,l⟩ := h.potential c
  have j : N.Levels f d := ⟨z,fun e u => r e ((k e).mpr u)⟩
  have w : d N.sink = p.length := by rw [l _ i,LabelQueue.level,← b,List.length_reverse];rfl
  exact ⟨p,b,N.shortest_of_levels ⟨s,fun e t => (k e).mp (a e t)⟩ j w,d,j,w⟩

omit [Fintype V] [DecidableEq V] in
theorem marked_exact (k : N.LabelsFor f ok) {Q : LabelQueue V (E × Bool)}
    (h : Q.Valid N.graph.paired ok N.source) (t : Q.pending = []) :
    (fun v => v ∈ Q.entries) = N.Reachable f := by
  unfold Reachable
  have u : (fun a => ok a = true) = (fun a => 0 < N.residual f a) := funext fun a => propext (k a)
  rw [← u]
  exact funext fun v => propext (h.exact t v)

theorem labelling (c : LabelQueue.Covers N.graph.paired out) (k : N.LabelsFor f ok) :
    let Q := LabelQueue.seek N.graph.paired ok out N.source N.sink
    (N.sink ∈ Q.entries ∧ ∃ p : N.Route, p.edges.reverse = Q.trace N.sink ∧ N.Shortest f p ∧
      ∃ d, N.Levels f d ∧ d N.sink = p.length) ∨
    (N.sink ∉ Q.entries ∧ Q.pending = [] ∧ (fun v => v ∈ Q.entries) = N.Reachable f) := by
  obtain ⟨h,r⟩ := LabelQueue.seek_spec c ok N.source N.sink
  by_cases i : N.sink ∈ (LabelQueue.seek N.graph.paired ok out N.source N.sink).entries
  · exact .inl ⟨i,N.label_found c k h i⟩
  exact .inr ⟨i,r.resolve_left i,N.marked_exact k h (r.resolve_left i)⟩

omit [DecidableEq V] in
theorem exists_shortest [Fintype E] (u : N.Augmentable f) :
    ∃ p, N.Shortest f p ∧ ∃ d, N.Levels f d ∧ d N.sink = p.length := by
  classical
  have c := N.graph.paired.outgoing_covers (L := univ.toList) (by simp)
  let ok := fun a => decide (0 < N.residual f a)
  have k : N.LabelsFor f ok := by simp [LabelsFor,ok]
  rcases N.labelling c k with ⟨_,p,_,a,r⟩|⟨n,_,l⟩
  · exact ⟨p,a,r⟩
  have i := (N.reaches_sink f).mpr u
  rw [← l] at i
  exact (n i).elim

omit [DecidableEq V] in
theorem shortest_potential [Fintype E] {p : N.Route} (a : N.Shortest f p) :
    ∃ d, N.Levels f d ∧ d N.sink = p.length := by
  obtain ⟨q,b,d,h,j⟩ := N.exists_shortest ⟨p,a.1⟩
  exact ⟨d,h,j.trans (le_antisymm (b.2 p (N.shortest_path a)) (a.2 q (N.shortest_path b)))⟩

end CapacityNetwork
end Xu
