import XuGraph.Chapter02.WeightedPaths

namespace Xu
open Finset
variable {V E W : Type*}

structure DijkstraState (V E W : Type*) where
  tree : PrimState V E
  dist : V → W

namespace DGraph
variable [DecidableEq V] [DecidableEq E] [AddCommMonoid W] [LinearOrder W]
  (D : DGraph V E) (w : E → W) (es : List E) (r : V) {s : DijkstraState V E W} {a : E}
  {n : ℕ}

def tentative (s : DijkstraState V E W) (a : E) := s.dist (D.tail a) + w a

def shortestPick (s : DijkstraState V E W) :=
  (D.available es s.tree.seen).argmin (D.tentative w s)

def shortestAdd (s : DijkstraState V E W) (a : E) : DijkstraState V E W :=
  ⟨D.grow s.tree a,Function.update s.dist (D.head a) (D.tentative w s a)⟩

def dijkstra : ℕ → DijkstraState V E W
  | 0 => ⟨⟨{r},∅⟩,fun _ => 0⟩
  | n+1 =>
    let s := dijkstra n
    match D.shortestPick w es s with
    | none => s
    | some a => D.shortestAdd w s a

def Accurate (n : ℕ) (s : DijkstraState V E W) :=
  D.RootedPartial r n s.tree ∧ s.dist r = 0 ∧
  ∀ v ∈ s.tree.seen, ∃ p : D.DirectedWalk r v, p.Simple ∧
    (∀ u ∈ p.vertices, u ∈ s.tree.seen) ∧ (∀ e ∈ p.edges, e ∈ s.tree.chosen) ∧
    p.pathWeight w = s.dist v ∧ ∀ q : D.DirectedWalk r v, s.dist v ≤ q.pathWeight w

omit [DecidableEq E] in
theorem shortest_pick (all : ∀ e, e ∈ es) (h : D.shortestPick w es s = some a) :
    D.Leaves s.tree.seen a ∧ ∀ b, D.Leaves s.tree.seen b →
      D.tentative w s a ≤ D.tentative w s b := by
  have t := Option.mem_def.mpr h
  exact ⟨(D.available_iff es all _).mp (List.argmin_mem t),
    fun _ q => List.le_of_mem_argmin ((D.available_iff es all _).mpr q) t⟩

omit [DecidableEq E] in
theorem shortest_none (all : ∀ e, e ∈ es) :
    D.shortestPick w es s = none ↔ ∀ a, ¬D.Leaves s.tree.seen a := by
  rw [shortestPick,List.argmin_eq_none]
  simp only [← D.available_iff es all]
  cases D.available es s.tree.seen with
  | nil => simp
  | cons x l => exact iff_of_false (by simp) (fun h => h x List.mem_cons_self)

omit [DecidableEq V] [DecidableEq E] in
theorem accurate_distance (t : D.Accurate w r n s) (v : V) (m : v ∈ s.tree.seen) :
    D.HasDistance w r v (s.dist v) := by
  obtain ⟨p,j,_,_,h,b⟩ := t.2.2 v m
  exact ⟨p,⟨p.simple_path D.compatible j,h.symm ▸ b⟩,h⟩

variable [IsOrderedCancelAddMonoid W]

theorem accurate_start (pos : ∀ e, 0 ≤ w e) :
    D.Accurate w r 0 (D.dijkstra w es r 0) := by
  simp only [dijkstra,Accurate,RootedPartial,card_singleton,zero_add,card_empty,
    mem_singleton,notMem_empty,IsEmpty.forall_iff,true_and,forall_eq]
  refine ⟨⟨fun _ => trivial,.refl⟩,.nil _,List.nodup_singleton _,?_,?_,?_,fun q => q.weight_nonneg pos⟩ <;>
    simp [Chain.vertices,Chain.edges,Chain.pathWeight]

theorem accurate_minimum (pos : ∀ e, 0 ≤ w e)
    (t : D.Accurate w r n s) (m : D.Leaves s.tree.seen a)
    (l : ∀ b, D.Leaves s.tree.seen b → D.tentative w s a ≤ D.tentative w s b) :
    D.Accurate w r (n+1) (D.shortestAdd w s a) := by
  have u : D.tail a ∈ s.tree.seen := m.1
  have z : D.head a ∉ s.tree.seen := m.2
  have root := t.1.2.2.1
  have same (v) (mv : v ∈ s.tree.seen) : (D.shortestAdd w s a).dist v = s.dist v :=
    Function.update_of_ne (show v ≠ D.head a from fun e => z (e ▸ mv)) _ _
  refine ⟨D.branch_step r t.1 m,(same r root).trans t.2.1,?_⟩
  intro v mv
  rcases mem_insert.mp mv with rfl|old
  · obtain ⟨p,j,b,e,eq,_⟩ := t.2.2 _ u
    let q := p.snoc a (show D.ends a = (D.tail a,D.head a) from rfl)
    have ht : (D.shortestAdd w s a).dist (D.head a) = D.tentative w s a :=
      Function.update_self _ _ _
    rw [ht]
    refine ⟨q,?_,?_,?_,?_,?_⟩
    · unfold q
      rw [Chain.Simple,Chain.snoc_vertices,List.nodup_append]
      exact ⟨j,List.nodup_singleton _,fun i f k g h' =>
        z ((h'.trans (List.mem_singleton.mp g)) ▸ b i f)⟩
    · intro i f
      unfold q at f
      rw [Chain.snoc_vertices,List.mem_append,List.mem_singleton] at f
      exact mem_insert.mpr (f.elim (fun m' => Or.inr (b _ m')) Or.inl)
    · intro i f
      simp only [q,Chain.snoc,Chain.append_edges,Chain.edges,List.mem_append,List.mem_singleton] at f
      exact mem_insert.mpr (f.elim (fun m' => Or.inr (e _ m')) Or.inl)
    · unfold q
      rw [Chain.weight_snoc,eq]; rfl
    intro p'
    have lb := D.first_exit_bound w pos (D.accurate_distance w r t)
      (b := D.tentative w s a) l p' root z
    rwa [t.2.1,zero_add] at lb
  obtain ⟨p,j,b,e,eq,minimal⟩ := t.2.2 v old
  rw [same _ old]
  exact ⟨p,j,fun i m' => mem_insert_of_mem (b i m'),fun i m' => mem_insert_of_mem (e i m'),eq,minimal⟩

theorem accurate_step (all : ∀ e, e ∈ es) (pos : ∀ e, 0 ≤ w e)
    (t : D.Accurate w r n s) (h : D.shortestPick w es s = some a) :
    D.Accurate w r (n+1) (D.shortestAdd w s a) :=
  D.accurate_minimum w r pos t (D.shortest_pick w es all h).1 (D.shortest_pick w es all h).2

end DGraph
end Xu
