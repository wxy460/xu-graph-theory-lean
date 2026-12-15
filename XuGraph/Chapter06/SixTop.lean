import XuGraph.Chapter06.SixTransfer

namespace Xu.UGraph
open scoped Classical
variable {V E : Type*} {G : UGraph V E} {x y z v w u t : V} {e f g r : E} {C : Set E}
open Finset
variable [Fintype V] [Fintype E] [DecidableEq V]
variable {k m n : ℕ} {U W : Finset V}

namespace Six

theorem free_neighbor (h : G.EdgeTight 6) (d : G.degree x = 6)
    (a : G.Adj x y) (b : G.degree y = 2) : 1 ≤ receive G x := by
  have t := h.simple.exclusiveNear_size a
  obtain ⟨v,m⟩ := card_pos.mp (show 0 < (G.exclusiveNear x y).card by omega)
  obtain ⟨n,u,z⟩ := mem_exclusiveNear.mp m
  obtain ⟨dv,r⟩ := near_tight h a u (by omega) n
  have c : (G.lightNear 6 v).card = 0 := by
    refine card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)
    intro w mw
    obtain ⟨g,dw⟩ := mem_lightNear.mp mw
    have j := r mw
    simp only [mem_insert,mem_singleton] at j
    rcases j with rfl|rfl
    · omega
    exact z (G.adj_symm g)
  have p : send G v x ≤ receive G x := single_le_sum (f := fun v => send G v x)
    (fun _ _ => Nat.zero_le _) (mem_near.mpr u)
  simpa [send,dv,c] using p

theorem one (h : G.EdgeTight 6) (d : G.degree x = 6) (q : (G.lightNear 6 x).card = 1) :
    spend G x ≤ 6 + receive G x := by
  rw [pays d (by omega),q]
  obtain ⟨y,m⟩ := card_eq_one.mp q
  rw [m,sum_singleton]
  by_cases b : G.degree y = 2
  · have a : y ∈ G.lightNear 6 x := by simp [m]
    have t := free_neighbor h d (mem_lightNear.mp a).1 b
    rw [share,if_pos b]
    omega
  unfold share
  split_ifs <;> omega

theorem many (h : G.EdgeTight 6) (d : G.degree x = 6) (q : 2 ≤ (G.lightNear 6 x).card) :
    spend G x ≤ 6 := by
  rw [pays d (by omega)]
  obtain ⟨v,a⟩ := card_pos.mp (show 0 < (G.lightNear 6 x).card by omega)
  have u := (mem_lightNear.mp a).2
  have l := short h (mem_lightNear.mp a).1
  have t (y : V) (b : y ∈ G.lightNear 6 x) :
      share (G.lightNear 6 x).card (G.degree y) ≤ (if (G.lightNear 6 x).card = 2 then 3 else 2) := by
    have := short h (mem_lightNear.mp b).1
    unfold share
    split_ifs <;> omega
  refine (sum_le_sum t).trans ?_
  rw [sum_const,smul_eq_mul]
  split <;> omega

theorem top (h : G.EdgeTight 6) (d : G.degree x = 6) : Balanced G x := by
  unfold Balanced
  rcases show (G.lightNear 6 x).card = 0 ∨ (G.lightNear 6 x).card = 1 ∨
      2 ≤ (G.lightNear 6 x).card by omega with q|q|q
  · have e : spend G x = 6 := by simp [spend,send,d,q,h.simple.near_card]
    omega
  · have := one h d q
    omega
  have := many h d q
  omega

end Six

end Xu.UGraph
