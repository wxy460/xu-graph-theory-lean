import XuGraph.Chapter04.RouteSigns
import XuGraph.Chapter01.LongPaths

namespace Xu
variable {V E : Type*}

structure LabelQueue (V E : Type*) where
  scanned : List V
  pending : List V
  trace : V → List E

namespace LabelQueue
variable {Q R T : LabelQueue V E} {s u v : V} {e : E} {D : DGraph V E} {ok : E → Bool}

def initial (s : V) : LabelQueue V E := ⟨[],[s],fun _ => []⟩

def entries (Q : LabelQueue V E) := Q.scanned ++ Q.pending

def level (Q : LabelQueue V E) (x : V) := (Q.trace x).length

def Later (Q R : LabelQueue V E) :=
  ∀ v ∈ Q.entries, v ∈ R.entries ∧ R.trace v = Q.trace v

theorem Later.refl (Q : LabelQueue V E) : Later Q Q := fun _ m => ⟨m,rfl⟩

theorem Later.trans (h : Later Q R) (g : Later R T) : Later Q T := by
  intro v m
  obtain ⟨n,a⟩ := h v m
  exact ⟨(g v n).1,(g v n).2.trans a⟩

theorem Later.level_eq (h : Later Q R) (m : v ∈ Q.entries) : R.level v = Q.level v :=
  congrArg List.length (h v m).2

def AtFront (Q : LabelQueue V E) (u : V) := ∃ L, Q.pending = u :: L

theorem AtFront.mem (h : AtFront Q u) : u ∈ Q.pending := by
  obtain ⟨L,a⟩ := h
  simp [a]

theorem queued (h : u ∈ Q.pending) : u ∈ Q.entries := List.mem_append_right _ h

theorem processed (h : u ∈ Q.scanned) : u ∈ Q.entries := List.mem_append_left _ h

def Relaxed (D : DGraph V E) (Q : LabelQueue V E) (a : E) :=
  D.head a ∈ Q.entries ∧ Q.level (D.head a) ≤ Q.level (D.tail a) + 1

theorem Relaxed.later (h : Relaxed D Q e) (l : Q.Later R) (i : D.tail e ∈ Q.entries) :
    Relaxed D R e := by
  refine ⟨(l _ h.1).1,?_⟩
  rw [l.level_eq h.1,l.level_eq i]
  exact h.2

structure Valid (D : DGraph V E) (ok : E → Bool) (s : V) (Q : LabelQueue V E) : Prop where
  unique : Q.entries.Nodup
  start : s ∈ Q.entries
  empty : Q.trace s = []
  path : ∀ v ∈ Q.entries, ∃ p : D.DirectedWalk s v, p.Simple ∧
    (∀ a ∈ p.edges, ok a = true) ∧ p.edges.reverse = Q.trace v ∧ ∀ x ∈ p.vertices, x ∈ Q.entries
  parent : ∀ v ∈ Q.entries, ∀ a L, Q.trace v = a :: L →
    D.head a = v ∧ D.tail a ∈ Q.entries ∧ Q.trace (D.tail a) = L
  scanned : ∀ a, D.tail a ∈ Q.scanned → ok a = true → Relaxed D Q a
  early : ∀ v ∈ Q.entries, ∀ u ∈ Q.pending, Q.level v ≤ Q.level u + 1
  fifo : Q.pending.Pairwise (fun x y => Q.level x ≤ Q.level y)

theorem initial_valid (D : DGraph V E) (ok : E → Bool) (s : V) :
    Valid D ok s (initial s) := by
  constructor
  · simp [entries,initial]
  · simp [entries,initial]
  · rfl
  · intro v m
    simp [entries,initial] at m
    subst v
    exact ⟨.nil _,by simp [Chain.Simple,Chain.edges,Chain.vertices,initial,entries]⟩
  · simp [initial]
  · simp [initial]
  · simp [initial,entries,level]
  simp [initial]

theorem Valid.first_le (h : Valid D ok s Q) (p : Q.AtFront u) (m : v ∈ Q.pending) :
    Q.level u ≤ Q.level v := by
  obtain ⟨L,a⟩ := p
  have l := h.fifo
  rw [a,List.pairwise_cons] at l
  rw [a,List.mem_cons] at m
  exact m.elim (fun d => d ▸ le_rfl) (l.1 _)

variable [DecidableEq V]

def push (Q : LabelQueue V E) (D : DGraph V E) (e : E) : LabelQueue V E :=
  ⟨Q.scanned,Q.pending ++ [D.head e],Function.update Q.trace (D.head e) (e :: Q.trace (D.tail e))⟩

theorem push_entries (Q : LabelQueue V E) (D : DGraph V E) (e : E) :
    (Q.push D e).entries = Q.entries ++ [D.head e] := by simp [push,entries]

theorem push_later (m : D.head e ∉ Q.entries) : Q.Later (Q.push D e) := by
  intro v n
  rw [push_entries]
  exact ⟨List.mem_append_left _ n,Function.update_of_ne (show v ≠ D.head e from fun a => m (a ▸ n)) _ _⟩

theorem level_push (Q : LabelQueue V E) (D : DGraph V E) (e : E) :
    (Q.push D e).level (D.head e) = Q.level (D.tail e) + 1 := by
  simp [level,push]

theorem Valid.push (h : Valid D ok s Q) (p : Q.AtFront (D.tail e)) (a : ok e = true)
    (m : D.head e ∉ Q.entries) : Valid D ok s (Q.push D e) := by
  have l := push_later m
  have r := queued p.mem
  refine ⟨?_,(l _ h.start).1,((l _ h.start).2.trans h.empty),?_,?_,?_,?_,?_⟩
  · rw [push_entries]
    simpa [List.nodup_append',h.unique] using m
  · intro v i
    rw [push_entries,List.mem_append,List.mem_singleton] at i
    rcases i with i|rfl
    · obtain ⟨q,b,c,d,g⟩ := h.path v i
      exact ⟨q,b,c,d.trans (l v i).2.symm,fun x n => (l x (g x n)).1⟩
    obtain ⟨q,b,c,d,g⟩ := h.path _ r
    have z : D.head e ∉ q.vertices := fun j => m (g _ j)
    refine ⟨q.snoc e (show D.ends e = (D.tail e,D.head e) from rfl),?_,?_,?_,?_⟩
    · rw [Chain.Simple,Chain.snoc_vertices]
      simpa [List.nodup_append',show q.vertices.Nodup from b] using z
    · simp [Chain.snoc,Chain.append_edges,Chain.edges]
      exact fun b t => t.elim (c _) (fun d => d.symm ▸ a)
    · simp [Chain.snoc,Chain.append_edges,Chain.edges,LabelQueue.push,d]
    rw [Chain.snoc_vertices,push_entries]
    simp only [List.mem_append,List.mem_singleton]
    exact fun x j => j.imp (g x) id
  · intro v i b L eq
    rw [push_entries,List.mem_append,List.mem_singleton] at i
    rcases i with i|rfl
    · rw [(l v i).2] at eq
      obtain ⟨j,u,g⟩ := h.parent v i b L eq
      exact ⟨j,(l _ u).1,((l _ u).2.trans g)⟩
    simp only [LabelQueue.push,Function.update_self,List.cons.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    exact ⟨rfl,(l _ r).1,(l _ r).2⟩
  · exact fun b i w => (h.scanned b i w).later l (processed i)
  · intro x i y j
    rw [push_entries,List.mem_append,List.mem_singleton] at i
    change y ∈ Q.pending ++ [D.head e] at j
    rw [List.mem_append,List.mem_singleton] at j
    rcases i with i|rfl <;> rcases j with j|rfl
    · rw [l.level_eq i,l.level_eq (queued j)]
      exact h.early _ i _ j
    · rw [l.level_eq i,level_push]
      exact (h.early _ i _ p.mem).trans (Nat.le_succ _)
    · rw [level_push,l.level_eq (queued j)]
      exact Nat.add_le_add_right (h.first_le p j) _
    exact Nat.le_succ _
  · rw [show (Q.push D e).pending = Q.pending ++ [D.head e] from rfl,List.pairwise_append]
    refine ⟨h.fifo.imp_of_mem ?_,by simp,?_⟩
    · intro x y i j t
      simpa only [l.level_eq (queued i),l.level_eq (queued j)] using t
    intro v i y j
    obtain rfl := List.mem_singleton.mp j
    rw [l.level_eq (queued i),level_push]
    exact h.early _ (queued i) _ p.mem

end LabelQueue
end Xu
