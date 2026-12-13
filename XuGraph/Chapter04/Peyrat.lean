import XuGraph.Chapter04.PairRoutes

namespace Xu
open Finset
variable {V E : Type*} {x y : V} {k n : ℕ}

def Chain.ShortEdges (R : E → V → V → Prop) (x y : V) (k n : ℕ) :=
  ∃ L : List (Chain R x y), L.length = k ∧ (L.flatMap Chain.edges).Nodup ∧
    ∀ p ∈ L, p.Simple ∧ p.length ≤ n

theorem Chain.ShortEdges.paths {R : E → V → V → Prop} {ends : E → Sym2 V}
    (ok : Chain.Compatible R ends) (h : Chain.ShortEdges R x y k n) :
    Chain.EdgePaths R x y k := by
  obtain ⟨L,rfl,a,b⟩ := h
  exact ⟨L,rfl,a,fun p m => p.simple_path ok (b p m).1⟩

namespace UGraph
variable (G : UGraph V E)

theorem reverse_short (p : Chain.ShortEdges G.step x y k n) : Chain.ShortEdges G.step y x k n := by
  obtain ⟨L,rfl,a,b⟩ := p
  let r (p : G.Walk x y) := p.reverse (fun _ _ _ t => t.trans (Sym2.eq_swap ..))
  have z (p : G.Walk x y) : (r p).edges = p.edges.reverse := p.reverse_edges _
  refine ⟨L.map r,List.length_map _,?_,?_⟩
  · rw [List.nodup_flatMap] at a ⊢
    refine ⟨?_,List.pairwise_map.mpr (a.2.imp ?_)⟩
    · intro p i
      obtain ⟨q,j,rfl⟩ := List.mem_map.mp i
      rw [z,List.nodup_reverse]
      exact a.1 q j
    intro p q h
    change (r p).edges.Disjoint (r q).edges
    rw [z,z,List.disjoint_left]
    intro e i j
    exact h (List.mem_reverse.mp i) (List.mem_reverse.mp j)
  intro p i
  obtain ⟨q,j,rfl⟩ := List.mem_map.mp i
  rw [Chain.length,z,List.length_reverse]
  exact ⟨by unfold r;rw [Chain.Simple,Chain.reverse_vertices,List.nodup_reverse];exact (b q j).1,
    (b q j).2⟩

variable [Fintype V] [Fintype E] [DecidableEq V]

theorem short_ordered (s : G.Simple) (hd : G.diameter ≤ 2) (d : x ≠ y)
    (h : G.degree x ≤ G.degree y) : Chain.ShortEdges G.step x y (G.degree x) 4 := by
  classical
  obtain ⟨P⟩ := G.pair_exists s h
  have select (a : ↥(G.nbr x)) : ∃ p : G.Walk x y, p.Simple ∧ p.length ≤ 4 ∧
      ∀ e ∈ p.edges, P.Uses a.val e := by
    obtain ⟨q,l,m⟩ := P.candidate s hd ((G.nbr_mem _ _).mp a.property)
    obtain ⟨p,v,_,t⟩ := q.erase_repetitions
    exact ⟨p,v,t.length_le.trans l,fun _ i => m _ (t.subset i)⟩
  choose f v l w using select
  let L := (univ : Finset ↥(G.nbr x)).toList
  refine ⟨L.map f,by simp [L,G.nbr_size s],List.nodup_flatMap.mpr ⟨?_,?_⟩,?_⟩
  · intro p j
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp j
    exact ((f a).simple_path (ends := G.ends) (fun _ _ _ g => g) (v a)).1
  · apply List.pairwise_map.mpr
    have t : L.Nodup := nodup_toList _
    apply t.imp
    intro a b u e i j
    exact P.free ((G.nbr_mem _ _).mp a.property) ((G.nbr_mem _ _).mp b.property)
      (fun g => u (Subtype.ext g)) d (w a e i) (w b e j)
  intro p j
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp j
  exact ⟨v a,l a⟩

theorem peyrat (s : G.Simple) (hd : G.diameter ≤ 2) (d : x ≠ y) :
    Chain.ShortEdges G.step x y (min (G.degree x) (G.degree y)) 4 := by
  rcases le_total (G.degree x) (G.degree y) with i|i
  · rw [min_eq_left i]
    exact G.short_ordered s hd d i
  rw [min_eq_right i]
  exact G.reverse_short (G.short_ordered s hd d.symm i)

end UGraph
end Xu
