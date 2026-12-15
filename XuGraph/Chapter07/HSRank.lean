import XuGraph.Chapter07.HSOrder

namespace Xu
open Finset Equiv
open scoped Classical
noncomputable section

namespace HigmanSims

variable {u v : V} {K : Team}

def neighbors (x : V) := univ.filter fun y => linked x y = true

def distant (x : V) := univ.filter fun y => y ≠ x ∧ linked x y = false

theorem near (x y : V) : y ∈ neighbors x ↔ graph.Adj x y := by simp [neighbors,link]

theorem far (x y : V) : y ∈ distant x ↔ y ≠ x ∧ ¬graph.Adj x y := by simp [distant,link]

theorem near_size : (neighbors 0).card = 22 := by decide +kernel
theorem far_size : (distant 0).card = 77 := by decide +kernel

theorem allowed {B : List V} (h : K ≤ group) (b : 0 ∈ B) (a : v ∈ orbit (anchors K B) u) :
    graph.Adj 0 u ↔ graph.Adj 0 v := by
  obtain ⟨p,g,rfl⟩ := member.mp a
  have m := (relGroup_mem.mp (h g.1)) 0 u
  rwa [g.2 0 b] at m

theorem moved {B : List V} (a : v ∈ orbit (anchors K B) u) (x : V) (b : x ∈ B) (n : u ≠ x) :
    v ≠ x := by
  obtain ⟨p,g,rfl⟩ := member.mp a
  exact fun t => n (p.injective (t.trans (g.2 x b).symm))

theorem sub : simple ≤ group := fun _ h => (simple_iff.mp h).1

theorem adj01 : graph.Adj 0 1 := (first_row _).mpr (by decide)
theorem not023 : ¬graph.Adj 0 23 := by rw [link]; decide

theorem first_sub (h : K ≤ group) : orbit (anchors K [0]) 1 ⊆ neighbors 0 :=
  fun _ a => (near _ _).mpr ((allowed h (by simp) a).mp adj01)

theorem rank_near : orbit (anchors simple [0]) 1 = neighbors 0 := by
  refine eq_of_subset_of_card_le (first_sub sub) ?_
  rw [near_size,← reached1]
  exact card_le_card (reached contains _ _ _)

theorem rank_far : orbit (anchors simple [0]) 23 = distant 0 := by
  refine eq_of_subset_of_card_le (fun v a => (far _ _).mpr ⟨moved a 0 (by simp) (by decide),
    fun e => not023 ((allowed sub (by simp) a).mpr e)⟩) ?_
  rw [far_size,← reached6]
  exact card_le_card (reached contains _ _ _)

theorem rank_other : orbit (anchors simple [1,0]) 2 = (neighbors 0).erase 1 := by
  refine eq_of_subset_of_card_le (fun v a => mem_erase.mpr ⟨moved a 1 (by simp) (by decide),
    (near _ _).mpr ((allowed sub (by simp) a).mp ((first_row _).mpr (by decide)))⟩) ?_
  rw [card_erase_of_mem ((near _ _).mpr adj01),near_size]
  exact reached2.symm.trans_le (card_le_card (reached contains _ _ _))

theorem classify (a : u ≠ 0) :
    u ∈ orbit (anchors simple [0]) 1 ∨ u ∈ orbit (anchors simple [0]) 23 := by
  rw [rank_near,rank_far,near,far]
  exact or_iff_not_imp_left.mpr fun h => ⟨a,h⟩

end HigmanSims

end
end Xu
