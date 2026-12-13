import XuGraph.Chapter06.PentagonFrame

namespace Xu.UGraph.PentagonFrame
open Finset
open scoped Classical
variable {V E : Type*} {G : UGraph V E} {v : V} {c : Fin 5 → V} (p : G.PentagonFrame v c)

include p

theorem double (i : Fin 5) (few : (spare G v c).Subsingleton) {w : V}
    (sw : w ∈ spare G v c) (e : G.Adj w (c i)) :
    ∃ a b, a ≠ b ∧ G.Adj v a ∧ G.Adj v b ∧ G.Adj (c i) a ∧ G.Adj (c i) b := by
  have ok (j : Fin 5) (q : side i j) (u) (s : u ∈ spare G v c) : ¬G.Adj u (c j) := by
    rw [few s sw]
    exact p.free _ _ _ (G.adj_symm e) (p.along q)
  obtain ⟨a,va,aa,ab⟩ := p.force (i-1) (ok _ (.inr (sub_add_cancel ..))) few
  obtain ⟨b,vb,ba,bb⟩ := p.force (i+1) (ok _ (.inl rfl)) few
  rw [sub_add_cancel] at ab
  rw [add_sub_cancel_right] at ba
  refine ⟨a,b,?_,va,vb,G.adj_symm ab,G.adj_symm ba⟩
  rintro rfl
  have q : ∀ j : Fin 5, side (j-1-1) (j+1+1) := by decide +kernel
  exact p.free _ _ _ aa bb (p.along (q i))

variable [Fintype V] [Fintype E] [DecidableEq V]

theorem extra_degree (s : G.Simple) (few : (spare G v c).Subsingleton) {w : V}
    (sw : w ∈ spare G v c) (i) (e : G.Adj w (c i)) : 5 ≤ G.degree (c i) := by
  obtain ⟨a,b,d,va,vb,ia,ib⟩ := p.double i few sw e
  have ax (j) : a ≠ c j := fun h => (p.far j).2 (h ▸ va)
  have bx (j) : b ≠ c j := fun h => (p.far j).2 (h ▸ vb)
  have wx (j) : w ≠ c j := fun h => sw.2 ⟨j,h.symm⟩
  have wa : w ≠ a := fun h => sw.1.2 (h.symm ▸ va)
  have wb : w ≠ b := fun h => sw.1.2 (h.symm ▸ vb)
  have lr : c (i-1) ≠ c (i+1) :=
    p.injective.ne ((by decide +kernel : ∀ j : Fin 5, j-1 ≠ j+1) i)
  let L : Finset V := {w,a,b,c (i-1),c (i+1)}
  have k : #L = 5 := by simp [L,wa,wb,d,ax,bx,wx,lr]
  rw [← G.lastSet_card s,← k]
  apply card_le_card
  intro x h
  simp only [L,mem_insert,mem_singleton] at h
  rw [G.lastSet_mem]
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact G.adj_symm e
  · exact ia
  · exact ib
  · exact p.along (.inr (sub_add_cancel ..))
  exact p.step _

theorem clones (s : G.Simple) (small : G.order ≤ 11) (hi : 4 ≤ G.degree v)
    (top : G.maxDegree = G.degree v) :
    ∃ a : Fin 5 → V, ∀ i, G.Adj v (a i) ∧ G.Adj (a i) (c (i-1)) ∧ G.Adj (a i) (c (i+1)) := by
  have size := far_size s v
  have b := p.spare_card
  have few : (spare G v c).Subsingleton := by
    have m : (spare G v c).ncard ≤ 1 := by omega
    exact fun _ i _ j => (Set.ncard_le_one (Set.toFinite _)).mp m _ i _ j
  have t (i) (w) (h : w ∈ spare G v c) : ¬G.Adj w (c i) := by
    intro e
    have a := (p.extra_degree s few h i e).trans
      ((show G.degree (c i) ≤ G.maxDegree from le_sup' G.degree (mem_univ _)).trans top.le)
    have := (Set.ncard_pos (Set.toFinite _)).mpr (show (spare G v c).Nonempty from ⟨w,h⟩)
    omega
  exact Classical.axiomOfChoice fun i => p.force i (t i) few

end Xu.UGraph.PentagonFrame
