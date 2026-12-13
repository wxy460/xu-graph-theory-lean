import XuGraph.Chapter04.VertexMenger
import XuGraph.Chapter01.Distance

namespace Xu
open Finset
variable {V E : Type*} {R : E → V → V → Prop} {x y : V} {n k : ℕ}

namespace Chain

structure InnerFamily (L : List (Chain R x y)) : Prop where
  nodup : L.Nodup
  apart : L.Pairwise InternallyDisjoint
  simple : ∀ p ∈ L, p.Simple

def ShortInner (R : E → V → V → Prop) (x y : V) (k n : ℕ) :=
  ∃ L : List (Chain R x y), L.length = k ∧ InnerFamily L ∧ ∀ p ∈ L, p.length ≤ n

theorem ShortInner.paths {ends : E → Sym2 V} (ok : Compatible R ends)
    (h : ShortInner R x y k n) : InnerPaths R x y k := by
  obtain ⟨L,rfl,a,_⟩ := h
  exact ⟨L,rfl,a.nodup,a.apart,fun p t => p.simple_path ok (a.simple p t)⟩

theorem ShortInner.mono (h : ShortInner R x y k n) {m : ℕ} (b : m ≤ k) :
    ShortInner R x y m n := by
  obtain ⟨L,rfl,a,f⟩ := h
  have t := List.take_sublist m L
  exact ⟨L.take m,List.length_take.trans (min_eq_left b),⟨t.nodup a.nodup,a.apart.sublist t,
    fun p i => a.simple p (t.subset i)⟩,fun p i => f p (t.subset i)⟩

theorem shorten (p : Chain R x y) :
    ∃ q : Chain R x y, q.Simple ∧ q.vertices ⊆ p.vertices ∧ q.length ≤ p.length := by
  obtain ⟨q,n,s,t⟩ := p.erase_repetitions
  exact ⟨q,n,s.subset,t.length_le⟩

end Chain

namespace DGraph
variable (D : DGraph V E) {e : E}

theorem order_on_path (p : D.DirectedWalk x y) (s : p.Simple) (t : e ∈ p.edges) :
    D.tail e ≠ y ∧ D.head e ≠ x := by
  induction p with
  | nil => exact nomatch t
  | @cons a b c g h q ih =>
    obtain ⟨m,r⟩ := List.nodup_cons.mp s
    rcases List.mem_cons.mp t with rfl|t
    · rw [tail,head,h]
      exact ⟨fun u : a = c => m (u.symm ▸ q.end_mem),fun u : b = a => m (u ▸ q.start_mem)⟩
    have u : D.head e ∈ q.vertices := q.vertex_of_edge D.compatible t (by simp [underlying])
    exact ⟨(ih r t).1,fun z => m (z ▸ u)⟩

theorem direct_only (p : D.DirectedWalk x y) (s : p.Simple) (t : e ∈ p.edges)
    (u : D.ends e = (x,y)) : p = .cons e u (.nil y) := by
  cases p with
  | nil => exact nomatch t
  | @cons a b c g h q =>
    obtain ⟨m,r⟩ := List.nodup_cons.mp s
    rcases List.mem_cons.mp t with rfl|t
    · obtain rfl : b = y := congrArg Prod.snd (h.symm.trans u)
      cases q with
      | nil => rfl
      | cons _ _ z => exact ((List.nodup_cons.mp r).1 z.end_mem).elim
    exact (m (q.vertex_of_edge D.compatible t (by rw [D.compatible u];simp))).elim

theorem inner_edges {p q : D.DirectedWalk x y} (a : p.Simple) (b : q.Simple)
    (h : p.InternallyDisjoint q) (w : p ≠ q) : p.EdgeDisjoint q := by
  apply List.disjoint_left.mpr
  intro e i j
  have t : D.tail e = x := (h _ (p.vertex_of_edge D.compatible i (by simp [underlying]))
    (q.vertex_of_edge D.compatible j (by simp [underlying]))).resolve_right (D.order_on_path p a i).1
  have u : D.head e = y := (h _ (p.vertex_of_edge D.compatible i (by simp [underlying]))
    (q.vertex_of_edge D.compatible j (by simp [underlying]))).resolve_left (D.order_on_path p a i).2
  have z : D.ends e = (x,y) := Prod.ext t u
  exact w ((D.direct_only p a i z).trans (D.direct_only q b j z).symm)

theorem family_edges {L : List (D.DirectedWalk x y)} (h : Chain.InnerFamily L) :
    (L.flatMap Chain.edges).Nodup := by
  rw [Chain.edge_family _ (fun p i => p.simple_path D.compatible (h.simple p i))]
  exact (h.apart.and h.nodup).imp_of_mem (fun i j u =>
    D.inner_edges (h.simple _ i) (h.simple _ j) u.1 u.2)

end DGraph
end Xu
