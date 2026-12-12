import XuGraph.Chapter02.MatrixTree

namespace Xu.DGraph
open Finset
variable {V E : Type*} (D : DGraph V E) [DecidableEq V] [DecidableEq E]

def sweep (s : Finset V) (e : E) : Finset V :=
  if D.tail e ∈ s then insert (D.head e) s
  else if D.head e ∈ s then insert (D.tail e) s else s

def visited (r : V) (l : List E) (k : ℕ) : Finset V :=
  (List.replicate k l).flatten.foldl D.sweep {r}

omit [DecidableEq E] in
theorem sweep_sound (r : V) (F : Finset E) (L : List E) (m : ∀ e ∈ L, e ∈ F)
    (s : Finset V) (h : ∀ x ∈ s, Relation.ReflTransGen (D.underlying.onEdges F).Adj r x) :
    ∀ x ∈ L.foldl D.sweep s, Relation.ReflTransGen (D.underlying.onEdges F).Adj r x := by
  induction L generalizing s with
  | nil => exact h
  | cons e l ih =>
    have a : (D.underlying.onEdges F).Adj (D.tail e) (D.head e) := ⟨⟨e,m e (by simp)⟩,rfl⟩
    refine ih (fun i u => m i (List.mem_cons_of_mem _ u)) _ ?_
    intro x hx
    unfold sweep at hx
    split at hx
    next b =>
      rcases mem_insert.mp hx with rfl|u
      · exact (h _ b).tail a
      exact h _ u
    split at hx
    next b =>
      rcases mem_insert.mp hx with rfl|u
      · exact (h _ b).tail ((D.underlying.onEdges F).adj_symm a)
      exact h _ u
    exact h _ hx

theorem visited_sound (r : V) (l : List E) (k : ℕ) :
    ∀ x ∈ D.visited r l k, Relation.ReflTransGen (D.underlying.onEdges l.toFinset).Adj r x := by
  apply D.sweep_sound
  · intro e m
    obtain ⟨s,p,t⟩ := List.mem_flatten.mp m
    rw [(List.mem_replicate.mp p).2] at t
    exact List.mem_toFinset.mpr t
  intro x m
  rw [mem_singleton.mp m]

variable [Fintype V]

theorem spanning_check (r : V) (l : List E) (k : ℕ)
    (size : l.toFinset.card + 1 = D.order) (cover : D.visited r l k = univ) :
    D.underlying.SpanningTree l.toFinset := by
  refine (D.underlying.onEdges l.toFinset).tree_size.mpr ⟨?_,by rw [UGraph.size,Fintype.card_coe];exact size⟩
  have h := D.visited_sound r l k
  rw [cover] at h
  exact fun x y => (D.underlying.onEdges l.toFinset).related.iseqv.trans
    ((D.underlying.onEdges l.toFinset).related.iseqv.symm (h x (mem_univ _))) (h y (mem_univ _))

end Xu.DGraph

namespace Xu.TreeListing
open Finset
variable {V : Type*} [DecidableEq V] [Fintype V] {n : ℕ} (D : DGraph V (Fin n)) (r : V)

def enumerate (k : ℕ) : List (List (Fin n)) :=
  ((List.finRange n).sublistsLen k).filter fun l => D.visited r l k = univ

theorem members {l : List (Fin n)} {k : ℕ} (m : l ∈ enumerate D r k) :
    l.Sublist (List.finRange n) ∧ l.length = k ∧ D.visited r l k = univ := by
  simpa only [enumerate,List.mem_filter,List.mem_sublistsLen,decide_eq_true_eq,and_assoc] using m

theorem distinct (k : ℕ) : ((enumerate D r k).map List.toFinset).Nodup := by
  apply List.Nodup.map_on _ ((List.nodup_sublistsLen k (List.nodup_finRange n)).filter _)
  intro a x b y e
  have ha := ((List.pairwise_lt_finRange n).sublist (members D r x).1).sortedLT
  have hb := ((List.pairwise_lt_finRange n).sublist (members D r y).1).sortedLT
  exact ha.eq_of_mem_iff hb fun i => by rw [← List.mem_toFinset,e,List.mem_toFinset]

theorem sound {k : ℕ} (size : k + 1 = D.order) {l : List (Fin n)} (m : l ∈ enumerate D r k) :
    D.underlying.SpanningTree l.toFinset := by
  obtain ⟨s,nl,c⟩ := members D r m
  apply D.spanning_check r l k _ c
  rwa [List.toFinset_card_of_nodup (s.nodup (List.nodup_finRange _)),nl]

theorem exhaustive {k : ℕ} (size : k + 1 = D.order)
    (length : (enumerate D r k).length = D.treeCount) :
    ((enumerate D r k).map List.toFinset).toFinset = D.underlying.spanningTrees := by
  apply eq_of_subset_of_card_le
  · intro F m
    obtain ⟨l,h,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
    exact D.underlying.trees_mem.mpr (sound D r size h)
  rw [List.toFinset_card_of_nodup (distinct D r k),List.length_map,length]
  exact le_rfl

end Xu.TreeListing
