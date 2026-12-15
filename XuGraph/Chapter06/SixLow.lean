import XuGraph.Chapter06.SixTop

namespace Xu.UGraph
open scoped Classical
variable {V E : Type*} {G : UGraph V E} {x y z v w u t : V} {e f g r : E} {C : Set E}
open Finset
variable [Fintype V] [Fintype E] [DecidableEq V]
variable {k m n : ℕ} {U W : Finset V}

namespace Six

theorem two (h : G.EdgeTight 6) (d : G.degree x = 2) : Balanced G x := by
  have r : (G.near x).card * 7 ≤ receive G x := by
    refine budget (Subset.refl _) ?_
    intro y m
    have a := mem_near.mp m
    have t := h.sum_degrees a
    have s := h.bounded y
    simp [paid a (by omega) (by omega : G.degree y = 6),d,share]
  rw [h.simple.near_card] at r
  rw [Balanced,low (by omega : G.degree x < 6)]
  omega

theorem three_tight (h : G.EdgeTight 6) (d : G.degree x = 3) (a : G.Adj x y)
    (dy : G.degree y = 5) : 10 ≤ receive G x := by
  have r : ((G.near x).erase y).card * 5 ≤ receive G x := by
    refine budget (erase_subset _ _) ?_
    intro v m
    obtain ⟨n,t⟩ := mem_erase.mp m
    have b := mem_near.mp t
    obtain ⟨dv,u⟩ := near_tight h a b (by omega) n
    have e : G.lightNear 6 v = {x} := by
      refine Subset.antisymm ?_ (singleton_subset_iff.mpr
        (mem_lightNear.mpr ⟨G.adj_symm b,by omega⟩))
      intro z mz
      have k := u mz
      simp only [mem_insert,mem_singleton] at k
      rcases k with rfl|rfl
      · exact mem_singleton_self _
      have := (mem_lightNear.mp mz).2
      omega
    simp [paid b (by omega) dv,e,d,share]
  rw [card_erase_of_mem (mem_near.mpr a),h.simple.near_card,d] at r
  exact r

theorem three (h : G.EdgeTight 6) (d : G.degree x = 3) : Balanced G x := by
  rw [Balanced,low (by omega : G.degree x < 6)]
  by_cases b : ∃ y, G.Adj x y ∧ G.degree y = 5
  · obtain ⟨_,a,t⟩ := b
    have := three_tight h d a t
    omega
  have r : (G.near x).card * 3 ≤ receive G x := by
    refine budget (Subset.refl _) ?_
    intro y m
    have a := mem_near.mp m
    have t := h.sum_degrees a
    have s := h.bounded y
    have n : G.degree y ≠ 5 := fun e => b ⟨y,a,e⟩
    rw [paid a (by omega) (by omega : G.degree y = 6),d]
    simp [share]
    split <;> decide
  rw [h.simple.near_card] at r
  omega

theorem four (h : G.EdgeTight 6) (d : G.degree x = 4) (a : G.Adj x y) : Balanced G x := by
  have r : (G.topNear 6 x).card * 2 ≤ receive G x := by
    refine budget (filter_subset _ _) ?_
    intro v m
    obtain ⟨b,t⟩ := mem_topNear.mp m
    simp [paid b d.le t,d,share]
  have := h.top_count a
  rw [Balanced,low (by omega : G.degree x < 6)]
  omega

theorem balance (h : G.EdgeTight 6) (x : V) (m : x ∈ G.busy) : Balanced G x := by
  obtain ⟨y,a⟩ := mem_busy.mp m
  have s := h.bounded x
  have t := h.bounded y
  have u := h.sum_degrees a
  rcases show G.degree x = 2 ∨ G.degree x = 3 ∨ G.degree x = 4 ∨ G.degree x = 5 ∨
      G.degree x = 6 by omega with d|d|d|d|d
  · exact two h d
  · exact three h d
  · exact four h d a
  · rw [Balanced,low (by omega : G.degree x < 6)]
    omega
  exact top h d

end Six

end Xu.UGraph
