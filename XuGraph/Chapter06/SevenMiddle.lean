import XuGraph.Chapter06.SevenIncome

namespace Xu.UGraph
open scoped Classical
variable {V E : Type*} {G : UGraph V E} {x y z v w u t : V} {e f g r : E} {C : Set E}
open Finset
variable [Fintype V] [Fintype E] [DecidableEq V]
variable {k m n : ℕ} {U W : Finset V}

namespace Seven

theorem tight_spend (h : G.EdgeTight 7) (d : G.degree x ≤ 6) (a : G.Adj x y)
    (p : G.degree x + G.degree y ≤ 9) : spend G x = send G x y := by
  unfold spend
  apply sum_eq_single_of_mem y (mem_near.mpr a)
  intro z m e
  have t := h.tight_neighbor a (mem_near.mp m) p e
  rw [send]
  split_ifs <;> omega

theorem six (h : G.EdgeTight 7) (d : G.degree x = 6) : Balanced G x := by
  unfold Balanced
  by_cases e : ∃ y, G.Adj x y ∧ G.degree y = 3
  · obtain ⟨y,a,t⟩ := e
    have b := h.simple.exclusiveNear_size a
    have r := receives_free h a (by omega) d.ge
    rw [if_pos d] at r
    rw [tight_spend h d.le a (by omega),show send G x y = 60 by simp [send,d,t]]
    omega
  have z : spend G x = 0 := by
    refine sum_eq_zero fun y m => ?_
    have n : G.degree y ≠ 3 := fun l => e ⟨y,mem_near.mp m,l⟩
    simp [send,d,n]
  omega

theorem five_tight (h : G.EdgeTight 7) (d : G.degree x = 5) (a : G.Adj x y)
    (p : G.degree y = 4) : Balanced G x := by
  have c := card_le_card (h.tight_pair a (by omega))
  rw [card_erase_of_mem (mem_near.mpr a),h.simple.near_card] at c
  have r := sparse_income (n := 30) (m := 2) d.le (by
    intro i _ u
    simp [d,share,u])
  rw [Balanced,tight_spend h (by omega) a (by omega),show send G x y = 30 by simp [send,d,p]]
  omega

theorem five (h : G.EdgeTight 7) (d : G.degree x = 5) : Balanced G x := by
  by_cases e : ∃ y, G.Adj x y ∧ G.degree y = 4
  · obtain ⟨_,a,t⟩ := e
    exact five_tight h d a t
  have z : spend G x = 0 := by
    refine sum_eq_zero fun y m => ?_
    have n : G.degree y ≠ 4 := fun l => e ⟨y,mem_near.mp m,l⟩
    simp [send,d,n]
  unfold Balanced
  by_cases l : (G.topNear 7 x).card ≤ 3
  · have b := h.degree_five_two d l
    have r := sparse_income (n := 30) (m := 2) d.le (by
      intro i _ u
      simp [d,share,u])
    omega
  have r := top_income (n := 15) d.le (by
    intro i _
    simp [d,share]
    split <;> decide)
  omega

end Seven

end Xu.UGraph
