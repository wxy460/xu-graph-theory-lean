import XuGraph.Chapter07.HSAnchors

namespace Xu
open Finset Equiv
open scoped Classical
noncomputable section

namespace HigmanSims

def options (B : List V) (x : V) : Finset V :=
  univ.filter (fun y => y ∉ B ∧ ∀ z ∈ B, linked x z = linked y z)

theorem bound (B : List V) (x : V) (a : x ∉ B) :
    (orbit (anchors group B) x).card ≤ (options B x).card := by
  apply card_le_card
  intro y j
  obtain ⟨p,h,rfl⟩ := member.mp j
  refine mem_filter.mpr ⟨mem_univ _,fun t => ?_,fun z i => ?_⟩
  · have e := p.injective (h.2 _ t)
    exact a (e ▸ t)
  exact ((preserves _).mp h.1 x z).trans (by rw [h.2 z i])

theorem upper_step (B : List V) (x : V) (a : x ∉ B) (k : ℕ) (c : (options B x).card = k)
    {n : ℕ} (m : Nat.card (anchors group (x :: B)) ≤ n) :
    Nat.card (anchors group B) ≤ k * n := by
  rw [← step group B x,← c]
  exact Nat.mul_le_mul (bound B x a) m

theorem possibilities0 : (options [] 0).card = 100 := by decide +kernel

theorem possibilities1 : (options [0] 1).card = 22 := by decide +kernel

theorem possibilities2 : (options [1,0] 2).card = 21 := by decide +kernel

theorem possibilities3 : (options [2,1,0] 3).card = 20 := by decide +kernel

theorem possibilities4 : (options [3,2,1,0] 23).card = 1 := by decide +kernel

theorem possibilities5 : (options [23,3,2,1,0] 4).card = 16 := by decide +kernel

theorem possibilities6 : (options [4,23,3,2,1,0] 9).card = 3 := by decide +kernel

theorem possibilities7 : (options [9,4,23,3,2,1,0] 12).card = 2 := by decide +kernel

theorem upper : Nat.card group ≤ 88704000 := by
  have start : Nat.card (anchors group [12,9,4,23,3,2,1,0]) ≤ 1 := trivial.le
  have h7 := upper_step _ _ (by decide) _ possibilities7 start
  have h6 := upper_step _ _ (by decide) _ possibilities6 h7
  have h5 := upper_step _ _ (by decide) _ possibilities5 h6
  have h4 := upper_step _ _ (by decide) _ possibilities4 h5
  have h3 := upper_step _ _ (by decide) _ possibilities3 h4
  have h2 := upper_step _ _ (by decide) _ possibilities2 h3
  have h1 := upper_step _ _ (by decide) _ possibilities1 h2
  have h0 := upper_step _ _ (by decide) _ possibilities0 h1
  rw [base] at h0
  exact h0

end HigmanSims

end
end Xu
