import XuGraph.Chapter06.GreedyOrder
import XuGraph.Chapter01.ShortestOdd

namespace Xu.UGraph
open Finset
open scoped Classical
variable {V E : Type*} {G : UGraph V E} {x : V}

theorem Paintable.join {S : Set V} {m k : ℕ} (p : G.Paintable k S)
    (q : G.Paintable m Sᶜ) : G.Colorable (k+m) := by
  obtain ⟨c,h⟩ := p
  obtain ⟨d,j⟩ := q
  let f (v : V) : Fin k ⊕ Fin m := if v ∈ S then .inl (c v) else .inr (d v)
  refine ⟨finSumFinEquiv ∘ f,fun a b e g => ?_⟩
  have t : f a = f b := finSumFinEquiv.injective g
  by_cases i : a ∈ S <;> by_cases l : b ∈ S <;> simp [f,i,l] at t
  · exact h a i b l e t
  exact j a i b l e t

theorem paint_small [Finite V] (l : G.Loopless) {S : Finset V} {k : ℕ}
    (d : ∀ x ∈ S, #{y ∈ S | G.Adj x y} ≤ k) : G.Paintable (k+1) ↑S := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp [ProperOn]⟩
  | @insert x s n ih =>
    obtain ⟨c,p⟩ := ih fun y i => (card_le_card (filter_subset_filter _
      (subset_insert x s))).trans (d y (mem_insert_of_mem i))
    have b : #(((insert x s).filter (G.Adj x)).image c) < k+1 :=
      Nat.lt_succ_of_le (card_image_le.trans (d x (mem_insert_self ..)))
    obtain ⟨f,h,_⟩ := p.extend_last l n b (fun y i e => mem_filter.mpr ⟨mem_insert_of_mem i,e⟩)
    exact ⟨f,by rw [coe_insert];exact h⟩

def OddIntersect (G : UGraph V E) :=
  ∀ ⦃x y⦄ (p : G.Walk x x) (q : G.Walk y y), p.OddCycle → q.OddCycle →
    ∃ z, z ∈ p.vertices ∧ z ∈ q.vertices

theorem OddIntersect.outside (h : G.OddIntersect) (p : G.Walk x x) (o : p.OddCycle) :
    G.Paintable 2 {z | z ∈ p.vertices}ᶜ := by
  let S := {z | z ∈ p.vertices}ᶜ
  rcases Set.eq_empty_or_nonempty S with m|m
  · change G.Paintable 2 S
    rw [m]
    exact ⟨fun _ => 0,by simp [ProperOn]⟩
  rw [paintable_iff m,colorable_two]
  rintro ⟨y,q,b,r⟩
  obtain ⟨t,e,g⟩ := q.map_vertices (T := G.step) Subtype.val
    (fun i u v a => (G.onVerts_adj m u v).mp ⟨i,a⟩)
  have u : t.OddCycle := by
    refine ⟨t.reduced_cycle (ends := G.ends) (fun _ _ _ h => h) ?_ (g.symm ▸ b.1)
      (fun eq => Nat.not_even_iff_odd.mpr r (g ▸ (eq ▸ even_two : Even t.length))),g.symm ▸ r⟩
    rw [e, ← List.map_tail]
    exact List.Nodup.map Subtype.val_injective b.2.1
  obtain ⟨v,i,j⟩ := h p t o u
  rw [e] at j
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp j
  exact a.property i

theorem paint_shortest_odd [Finite V] (l : G.Loopless) (p : G.Walk x x) (o : p.ShortestOdd) :
    G.Paintable 3 {z | z ∈ p.vertices} := by
  let S := p.vertices.tail.toFinset
  have eq : {z | z ∈ p.vertices} = (↑S : Set V) := by
    ext z
    exact ⟨fun i => List.mem_toFinset.mpr (o.1.1.mem_tail i),
      fun i => List.mem_of_mem_tail (List.mem_toFinset.mp i)⟩
  rw [eq]
  refine paint_small (k := 2) l ?_
  intro w m
  by_cases h : 5 ≤ p.length
  · by_contra! a
    obtain ⟨a,i,b,j,c,k,u,v,t⟩ := two_lt_card.mp a
    have mem (z) (i : z ∈ S.filter (G.Adj w)) := List.mem_of_mem_tail
      (List.mem_toFinset.mp (mem_filter.mp i).1)
    exact G.shortest_odd_neighbors p o h (mem _ i) (mem _ j) (mem _ k) u v t
      (mem_filter.mp i).2 (mem_filter.mp j).2 (mem_filter.mp k).2
  have lt : #(S.filter (G.Adj w)) < #S :=
    card_lt_card ⟨filter_subset _ _,fun s => l.ne (mem_filter.mp (s m)).2 rfl⟩
  have len : #S = p.length := by
    rw [show S = p.vertices.tail.toFinset from rfl,List.toFinset_card_of_nodup o.1.1.2.1,
      List.length_tail,p.length_vertices,Nat.add_sub_cancel]
  have := Nat.odd_iff.mp o.1.2
  exact Nat.le_of_lt_succ (lt.trans_le (show #S ≤ 3 by omega))

theorem OddIntersect.five [Finite V] (h : G.OddIntersect) (l : G.Loopless) : G.Colorable 5 := by
  by_cases s : Chain.HasOddCycle G.step
  · obtain ⟨x,p,o⟩ := Chain.exists_shortest_odd (ends := G.ends) (fun _ _ _ a => a) s
    exact (paint_shortest_odd l p o).join (h.outside p o.1)
  exact (colorable_two.mpr s).mono (by decide)

end Xu.UGraph
