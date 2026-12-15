import XuGraph.Chapter06.SevenIncome

namespace Xu.UGraph
open scoped Classical
variable {V E : Type*} {G : UGraph V E} {x y z v w u t : V} {e f g r : E} {C : Set E}
open Finset
variable [Fintype V] [Fintype E] [DecidableEq V]
variable {k m n : ℕ} {U W : Finset V}

namespace Seven

theorem free_spend (s : G.Simple) (d : G.degree x = 7)
    (m : (G.lightNear 7 x).card = 0) : spend G x ≤ 56 := by
  unfold spend
  by_cases e : (G.lowNear 7 x).card = 1
  · have p : ∀ y ∈ G.near x, send G x y ≤ 6 + (if G.degree y ≠ 7 then 14 else 0) := by
      intro y _
      rw [send,if_pos d,if_pos m]
      split_ifs <;> omega
    refine (sum_le_sum p).trans ?_
    rw [sum_add_distrib,sum_const,smul_eq_mul,s.near_card,d,← sum_filter,
      sum_const,smul_eq_mul,show ((G.near x).filter fun y => G.degree y ≠ 7).card = 1 from e]
  · have p : ∀ y ∈ G.near x, send G x y ≤ 6 := fun y _ => by simp [send,d,m,e]
    refine (quota _ p).trans ?_
    rw [s.near_card,d]
    decide

theorem one_spend (h : G.EdgeTight 7) (d : G.degree x = 7)
    (m : (G.lightNear 7 x).card = 1) : spend G x ≤ 60 + receive G x := by
  rw [light_spend d (by omega),m]
  obtain ⟨y,my⟩ := card_eq_one.mp m
  have a := (mem_lightNear.mp (show y ∈ G.lightNear 7 x by simp [my])).1
  rw [my,sum_singleton]
  by_cases b : G.degree y = 2
  · have s := h.simple.exclusiveNear_size a
    have t := receives_free h a (by omega) (by omega)
    rw [if_neg (by omega : G.degree x ≠ 6)] at t
    rw [share,if_pos b]
    omega
  unfold share
  split_ifs <;> omega

theorem pair_mark (h : G.EdgeTight 7) (d : G.degree x = 7)
    (m : (G.lightNear 7 x).card = 2)
    (a : y ∈ G.lightNear 7 x) (dy : G.degree y = 3)
    (b : z ∈ G.lightNear 7 x) (n : z ≠ y) : z ∈ marks G x := by
  obtain ⟨e,t⟩ := mem_lightNear.mp b
  have := light_short h e
  exact near_three h d (mem_lightNear.mp a).1 dy e n (by omega) (by omega)

theorem two_spend (h : G.EdgeTight 7) (d : G.degree x = 7)
    (m : (G.lightNear 7 x).card = 2) :
    spend G x ≤ 60 + 30 * (marks G x).card := by
  rw [light_spend d (by omega),m]
  obtain ⟨y,z,n,e⟩ := card_eq_two.mp m
  have a : y ∈ G.lightNear 7 x := by simp [e]
  have b : z ∈ G.lightNear 7 x := by simp [e]
  have l := light_short h (mem_lightNear.mp a).1
  have u := light_short h (mem_lightNear.mp b).1
  rw [e,sum_pair n]
  have q {i : ℕ} (p : 2 < i) : share 2 i ≤ (if i = 3 then 60 else 30) := by
    unfold share
    split_ifs <;> omega
  refine (Nat.add_le_add (q (i := G.degree y) (by omega))
    (q (i := G.degree z) (by omega))).trans ?_
  split_ifs with dy dz dz
  · have r := one_lt_card.mpr ⟨y,pair_mark h d m b dz a n,z,pair_mark h d m a dy b n.symm,n⟩
    omega
  · have r := card_pos.mpr ⟨z,pair_mark h d m a dy b n.symm⟩
    omega
  · have r := card_pos.mpr ⟨y,pair_mark h d m b dz a n⟩
    omega
  · omega

end Seven

end Xu.UGraph
