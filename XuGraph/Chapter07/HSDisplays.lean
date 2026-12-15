import XuGraph.Chapter07.HSResults

namespace Xu
open Finset Equiv
open scoped Classical
noncomputable section

namespace HigmanSims

def turn (i : Tag) : ℕ := ([15,11,5,4,3,3,3,5,11,2] : List ℕ).get i

set_option maxHeartbeats 4000000 in
theorem turns (i : Tag) : orderOf (gen i) = turn i := by
  have a : ∀ j : Tag, 0 < turn j ∧ (∀ x, (applyTo j)^[turn j] x = x) ∧
      ∀ k : Fin (turn j), 0 < k.val → ∃ x, (applyTo j)^[k.val] x ≠ x := by decide +kernel
  rw [orderOf_eq_iff (a i).1]
  constructor
  · ext x : 1
    rw [Perm.coe_pow]
    exact (a i).2.1 x
  intro k l b e
  obtain ⟨x,f⟩ := (a i).2.2 ⟨k,l⟩ b
  have m := DFunLike.congr_fun e x
  rw [Perm.coe_pow] at m
  exact f m

theorem eleven_products (i : Fin 8) : orderOf (gen i.castSucc.castSucc * gen 8) = 11 := by
  have m : ∀ j : Fin 8, ∃ x, applyTo j.castSucc.castSucc (applyTo 8 x) ≠ x := by decide +kernel
  rcases (Nat.dvd_prime (by decide : Nat.Prime 11)).mp (orderOf_dvd_of_pow_eq_one (powers.2 i))
      with e|e
  · obtain ⟨x,h⟩ := m i
    exact (h (DFunLike.congr_fun (orderOf_eq_one_iff.mp e) x)).elim
  exact e

theorem parity (i : Tag) : gen i ∈ simple ↔ i.val < 9 := by
  by_cases a : i.val < 8
  · exact iff_of_true (contains _ a) (by omega)
  have b : i = 8 ∨ i = 9 := (by decide : ∀ j : Tag, ¬ j.val < 8 → j = 8 ∨ j = 9) i a
  rcases b with rfl|rfl
  · exact iff_of_true (eleven_even powers.1 (aut _)) (by decide)
  rw [simple_iff,odd]
  simp

end HigmanSims

end
end Xu
