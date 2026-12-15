import XuGraph.Chapter06.SevenIncome

namespace Xu.UGraph
open scoped Classical
variable {V E : Type*} {G : UGraph V E} {x y z v w u t : V} {e f g r : E} {C : Set E}
open Finset
variable [Fintype V] [Fintype E] [DecidableEq V]
variable {k m n : ℕ} {U W : Finset V}

namespace Seven

theorem two (h : G.EdgeTight 7) (d : G.degree x = 2) : Balanced G x := by
  have b : (G.near x).card * 90 ≤ receive G x := by
    apply gets (Subset.refl _)
    intro y m
    have a := mem_near.mp m
    have s := h.sum_degrees a
    have u := h.bounded y
    rw [from_top a (by omega) (by omega),d,share,if_pos rfl]
  rw [h.simple.near_card] at b
  rw [Balanced,two_marks h.simple d,zero_spend (by omega : G.degree x ≤ 4)]
  omega

theorem three (h : G.EdgeTight 7) (d : G.degree x = 3) : Balanced G x := by
  have b : (G.near x).card * 60 ≤ receive G x := by
    apply gets (Subset.refl _)
    intro y m
    have a := mem_near.mp m
    have s := h.sum_degrees a
    have u := h.bounded y
    by_cases t : G.degree y = 7
    · simp [from_top a (by omega) t,d,share]
    have e : G.degree y = 6 := by omega
    simp [send,d,e]
  rw [h.simple.near_card] at b
  rw [Balanced,zero_spend (by omega : G.degree x ≤ 4)]
  omega

theorem four_tight (h : G.EdgeTight 7) (d : G.degree x = 4)
    (a : G.Adj x y) (p : G.degree y = 5) : 120 ≤ receive G x := by
  have b : (G.near x).card * 30 ≤ receive G x := by
    apply gets (Subset.refl _)
    intro z m
    by_cases e : z = y
    · simp [e,send,p,d]
    have g := mem_near.mp m
    have t := h.tight_neighbor a g (by omega) e
    rw [from_top g (by omega) t,d]
    simp [share]
    split <;> decide
  rw [h.simple.near_card,d] at b
  exact b

theorem four_three (h : G.EdgeTight 7) (d : G.degree x = 4)
    (a : G.Adj x y) (p : G.degree y = 6) (b : (G.topNear 7 x).card = 3) :
    120 ≤ receive G x := by
  obtain ⟨v,m⟩ := h.degree_four_one d a p
  obtain ⟨⟨av,dv⟩,l⟩ := mem_sparseTop.mp m
  have i : v ∈ G.topNear 7 x := mem_topNear.mpr ⟨av,dv⟩
  have r : send G v x = 60 := by
    have n := card_pos.mpr (show (G.lightNear 7 v).Nonempty from
      ⟨x,mem_lightNear.mpr ⟨G.adj_symm av,by omega⟩⟩)
    rw [from_top av (by omega) dv,d,show (G.lightNear 7 v).card = 1 by omega]
    rfl
  have q (z : V) (mz : z ∈ G.topNear 7 x) : 30 + (if z = v then 30 else 0) ≤ send G z x := by
    by_cases e : z = v
    · simp [e,r]
    obtain ⟨g,t⟩ := mem_topNear.mp mz
    rw [from_top g (by omega) t,d,if_neg e]
    simp [share]
    split <;> decide
  refine le_trans ?_ ((sum_le_sum q).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)))
  rw [sum_add_distrib,sum_ite_eq' _ v,sum_const,smul_eq_mul,b,if_pos i]

theorem four (h : G.EdgeTight 7) (d : G.degree x = 4) : Balanced G x := by
  rw [Balanced,zero_spend d.le,d]
  suffices 120 ≤ receive G x by omega
  by_cases s : (G.topNear 7 x).card ≤ 2
  · have b := h.degree_four_two d s
    have r := sparse_income (n := 60) (m := 1) (by omega : G.degree x ≤ 5) (by
      intro i l u
      rw [d,show i = 1 by omega]
      decide)
    omega
  by_cases t : 4 ≤ (G.topNear 7 x).card
  · have r := top_income (n := 30) (by omega : G.degree x ≤ 5) (by
      intro i _
      simp [d,share]
      split <;> decide)
    omega
  have e := h.simple.split_near 7 x
  obtain ⟨y,m⟩ := card_pos.mp (show 0 < (G.lowNear 7 x).card by omega)
  obtain ⟨a,l⟩ := mem_lowNear.mp m
  have u := h.bounded y
  have g := h.sum_degrees a
  rcases show G.degree y = 5 ∨ G.degree y = 6 by omega with p|p
  · exact four_tight h d a p
  exact four_three h d a p (by omega)

end Seven

end Xu.UGraph
