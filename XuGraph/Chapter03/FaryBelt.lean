import XuGraph.Chapter03.FaryLink
import XuGraph.Chapter03.OuterBounds

namespace Xu.Fary
open Set UGraph
open scoped Classical

variable {V E : Type*} {G : UGraph V E} {r : V} {l : List V}

structure Belt (G : UGraph V E) (r : V) (l : List V) : Prop where
  nd : l.Nodup
  mem : ∀ v, v ∈ l ↔ G.Adj r v
  chain : l.IsChain G.Adj
  endEdge : ∀ a b, l.head? = some a → l.getLast? = some b → G.Adj b a

theorem separate (d : l.Nodup) (n : 2 ≤ l.length) {x y : V}
    (a : l.head? = some x) (b : l.getLast? = some y) : x ≠ y := by
  obtain ⟨p,rfl⟩ := List.head?_eq_some_iff.mp a
  cases p with
  | nil => simp at n
  | cons z q =>
    have g : y ∈ z :: q := List.mem_of_getLast? (by
      obtain ⟨p,h⟩ := List.getLast?_eq_some_iff.mp b
      cases p with
      | nil => simp at h
      | cons u p => exact List.getLast?_eq_some_iff.mpr ⟨p,(List.cons.inj h).2⟩)
    exact fun h => (List.nodup_cons.mp d).1 (h.symm ▸ g)

theorem Belt.size [Fintype V] [Fintype E] (k : Belt G r l) (s : G.Simple) :
    l.length = G.degree r := by
  have a : {v | G.Adj r v} = (↑l.toFinset : Set V) := by ext;simp [k.mem]
  rw [← neighbor_count s,a,Set.ncard_coe_finset,List.toFinset_card_of_nodup k.nd]

theorem get_belt [Fintype V] [Fintype E] (m : G.MaximalPlanar) (n : 4 ≤ G.order) (r : V) :
    ∃ l, Belt G r l := by
  obtain ⟨R⟩ := m.2.1
  obtain ⟨U,p,h,t⟩ := dual_link R m (by omega) r
  have other (e) : ∃ y, e ∈ p.edges → G.ends e = s(r,y) := by
    by_cases a : e ∈ p.edges
    · obtain ⟨y,k⟩ := Inc.other_end ((inc_cut_iff m.1.1).mp ((t e).mpr a))
      exact ⟨y,fun _ => k⟩
    exact ⟨r,fun i => (a i).elim⟩
  choose f hf using other
  have inj (i) (a : i ∈ p.edges) (j) (b : j ∈ p.edges) (q : f i = f j) : i = j :=
    m.1.2 (by rw [hf _ a,hf _ b,q])
  have step (i) (a : i ∈ p.edges) (j) (b : j ∈ p.edges) (d : i ≠ j)
      (D) (u : R.dual.Inc i D) (v : R.dual.Inc j D) : G.Adj (f i) (f j) :=
    R.maximal_clique m D (R.touches_of_inc ((R.dual_inc _ _).mp u)
      (by simp [Inc,hf _ a])) (R.touches_of_inc ((R.dual_inc _ _).mp v)
      (by simp [Inc,hf _ b])) (fun l => d (inj _ a _ b l))
  have ct : p.edges.toFinset = G.vertexCuts r := by ext;simp [t]
  have len := m.degree_three n r
  rw [← size_cut m.1.1,← ct,List.toFinset_card_of_nodup h.2.2] at len
  refine ⟨_,List.Nodup.map_on inj h.2.2,?_,walk_edges p f G.Adj step h.2.2,?_⟩
  · intro v
    rw [List.mem_map]
    constructor
    · rintro ⟨e,i,rfl⟩
      exact ⟨e,hf _ i⟩
    rintro ⟨e,a⟩
    have i := (t e).mp ((inc_cut_iff m.1.1).mpr (by simp [Inc,a]))
    exact ⟨e,i,by have z := Sym2.eq_iff.mp ((hf _ i).symm.trans a);grind⟩
  intro a b i j
  rw [List.head?_map,Option.map_eq_some_iff] at i
  rw [List.getLast?_map,Option.map_eq_some_iff] at j
  obtain ⟨e,u,rfl⟩ := i
  obtain ⟨z,v,rfl⟩ := j
  exact step _ (List.mem_of_getLast? v) _ (List.mem_of_mem_head? u)
    (separate h.2.2 (by omega) u v).symm U (end_inc p v) (begin_inc p u)

end Xu.Fary
