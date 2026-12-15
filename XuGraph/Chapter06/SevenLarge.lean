import XuGraph.Chapter06.SevenTop

namespace Xu.UGraph
open scoped Classical
variable {V E : Type*} {G : UGraph V E} {x y z v w u t : V} {e f g r : E} {C : Set E}
open Finset
variable [Fintype V] [Fintype E] [DecidableEq V]
variable {k m n : ℕ} {U W : Finset V}

namespace Seven

theorem three_spend (h : G.EdgeTight 7) (d : G.degree x = 7)
    (m : (G.lightNear 7 x).card = 3) :
    spend G x ≤ 60 + 30 * (marks G x).card := by
  rw [light_spend d (by omega),m]
  have b (y : V) (a : y ∈ G.lightNear 7 x) :
      share 3 (G.degree y) ≤ (if G.degree y = 4 then 30 else 15) := by
    have := light_short h (mem_lightNear.mp a).1
    unfold share
    split_ifs <;> omega
  by_cases c : (marks G x).Nonempty
  · have r := card_pos.mpr c
    have t (y : V) (a : y ∈ G.lightNear 7 x) : share 3 (G.degree y) ≤ 30 := by
      refine (b y a).trans ?_
      split <;> decide
    refine (quota _ t).trans ?_
    omega
  have u : ((G.lightNear 7 x).filter fun y => G.degree y = 4).card ≤ 1 := by
    by_contra! j
    obtain ⟨y,l,z,r,n⟩ := one_lt_card.mp j
    obtain ⟨a,p⟩ := mem_filter.mp l
    obtain ⟨v,w⟩ := mem_filter.mp r
    obtain ⟨t,o,t₁,t₂⟩ := FanPalette.fresh_two m.ge y z
    obtain ⟨at',dt⟩ := mem_lightNear.mp o
    exact c ⟨z,near_four h d (mem_lightNear.mp a).1 p (mem_lightNear.mp v).1 n.symm w
      at' (by omega) t₁ t₂⟩
  have f (y : V) (a : y ∈ G.lightNear 7 x) :
      share 3 (G.degree y) ≤ 15 + (if G.degree y = 4 then 15 else 0) := by
    refine (b y a).trans ?_
    split <;> decide
  refine (sum_le_sum f).trans ?_
  rw [sum_add_distrib,sum_const,smul_eq_mul,← sum_filter,sum_const,smul_eq_mul]
  omega

theorem many_spend (h : G.EdgeTight 7) (d : G.degree x = 7)
    (m : 4 ≤ (G.lightNear 7 x).card) : spend G x ≤ 60 := by
  rw [light_spend d (by omega)]
  obtain ⟨y,my⟩ := card_pos.mp (show 0 < (G.lightNear 7 x).card by omega)
  have u := (mem_lightNear.mp my).2
  have l := light_short h (mem_lightNear.mp my).1
  have b (z : V) (a : z ∈ G.lightNear 7 x) :
      share (G.lightNear 7 x).card (G.degree z) ≤ 15 := by
    have := light_short h (mem_lightNear.mp a).1
    unfold share
    split_ifs <;> omega
  refine (quota _ b).trans ?_
  omega

theorem seven (h : G.EdgeTight 7) (d : G.degree x = 7) : Balanced G x := by
  unfold Balanced
  let r := (G.lightNear 7 x).card
  rcases show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ 4 ≤ r by omega with a|a|a|a|a
  · have := free_spend h.simple d a
    omega
  · have := one_spend h d a
    omega
  · have := two_spend h d a
    omega
  · have := three_spend h d a
    omega
  have := many_spend h d a
  omega

end Seven

end Xu.UGraph
