import XuGraph.Chapter07.HSParameters

namespace Xu
open Finset Equiv
open scoped Classical
noncomputable section

namespace HigmanSims

variable {u v x y z : V} {p : Perm V}

def block (z : V) := neighbors 0 ∩ neighbors z

theorem six (a : z ∈ distant 0) : (block z).card = 6 := by
  obtain ⟨n,h⟩ := (far 0 z).mp a
  rw [← shared_second n h]
  unfold UGraph.shared
  congr 1
  ext t
  simp [block,near]

theorem independent (a : x ∈ neighbors 0) (b : y ∈ neighbors 0) : ¬graph.Adj x y := by
  intro h
  have f := shared_first ((near _ _).mp a)
  have m : 0 < graph.shared 0 x :=
    card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,(near _ _).mp b,h⟩⟩
  exact (Nat.ne_of_gt m) f

theorem point (a : x ∈ neighbors 0) : graph.Adj x z ↔ x ∈ block z := by
  simp [block,a,near]
  exact ⟨graph.adj_symm,graph.adj_symm⟩

theorem blocks_at (h : p ∈ group) (s : p 0 = 0) (z x : V) :
    p x ∈ block (p z) ↔ x ∈ block z := by
  have a := (relGroup_mem.mp h) 0 x
  rw [s] at a
  simp only [block,mem_inter,near,← a,← (relGroup_mem.mp h) z x]

theorem disjoint_at (h : p ∈ group) (s : p 0 = 0) (u v : V) :
    Disjoint (block (p u)) (block (p v)) ↔ Disjoint (block u) (block v) := by
  simp only [disjoint_left]
  constructor
  · exact fun f x a b => f ((blocks_at h s u x).mpr a) ((blocks_at h s v x).mpr b)
  intro f x a b
  obtain ⟨w,rfl⟩ := p.surjective x
  exact f ((blocks_at h s u w).mp a) ((blocks_at h s v w).mp b)

set_option maxHeartbeats 4000000 in
theorem apart : ∀ y ∈ distant 0, linked 23 y = true ↔ Disjoint (block 23) (block y) := by
  decide +kernel

theorem join (a : u ∈ distant 0) (b : v ∈ distant 0) :
    graph.Adj u v ↔ Disjoint (block u) (block v) := by
  rw [← rank_far] at a
  obtain ⟨p,h,rfl⟩ := member.mp a
  obtain ⟨w,rfl⟩ := p.surjective v
  have g := sub h.1
  have r := h.2 0 (by simp)
  have s : w ∈ distant 0 := by
    rw [far] at b ⊢
    rw [← r,p.injective.ne_iff,← (relGroup_mem.mp g) 0 w] at b
    exact b
  rw [← (relGroup_mem.mp g) 23 w,disjoint_at g r,link]
  exact apart _ s

theorem rank_third : orbit (anchors simple [2,1,0]) 3 = ((neighbors 0).erase 1).erase 2 := by
  refine eq_of_subset_of_card_le ?_ ?_
  · intro y a
    exact mem_erase.mpr ⟨moved a 2 (by simp) (by decide),mem_erase.mpr
      ⟨moved a 1 (by simp) (by decide),(near _ _).mpr
        ((allowed sub (by simp) a).mp ((first_row _).mpr (by decide)))⟩⟩
  rw [card_erase_of_mem (by decide +kernel : (2 : V) ∈ (neighbors 0).erase 1),
    card_erase_of_mem ((near _ _).mpr adj01),near_size]
  exact reached3.symm.trans_le (card_le_card (reached contains _ _ _))

end HigmanSims

end
end Xu
