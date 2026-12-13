import XuGraph.Chapter07.CayleySixAudit

namespace Xu
open Subgroup MulAction
open scoped Classical
noncomputable section

namespace Cayley.Small
universe u v
variable {V : Type u} {G : Type v} [Group G] {p d : ℕ} {R : V → V → Prop}

namespace Six

def perm (x : Board) : Equiv.Perm (Fin 3) where
  toFun i := x.2 + sign x.1 i
  invFun i := sign x.1 (i - x.2)
  left_inv i := by revert x i;decide +kernel
  right_inv i := by revert x i;decide +kernel

theorem symmetric : letI := groupLaw true
    Nonempty (Board ≃* Equiv.Perm (Fin 3)) := by
  letI := groupLaw true
  have h : Function.Injective perm := by
    have r : ∀ x y, perm x 0 = perm y 0 → perm x 1 = perm y 1 → x = y := by decide +kernel
    exact fun {x y} e => r _ _ (congrArg (· 0) e) (congrArg (· 1) e)
  have p : Function.Bijective perm :=
    (Fintype.bijective_iff_injective_and_card perm).mpr
      ⟨h,by rw [Fintype.card_perm,Fintype.card_fin];decide⟩
  have u : ∀ x y i, perm (product true x y) i = perm x (perm y i) := by decide +kernel
  exact ⟨⟨Equiv.ofBijective _ p,fun x y => Equiv.ext (u x y)⟩⟩

def coord : Board ≃ Fin 2 × Fin 3 where
  toFun x := (if x.1 then 1 else 0,x.2)
  invFun t := (decide (t.1 = 1),t.2)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem direct : letI := groupLaw false
    Nonempty (Board ≃* Multiplicative (Fin 2 × Fin 3)) := by
  letI := groupLaw false
  have c : ∀ x y, coord (product false x y) = coord x + coord y := by decide +kernel
  exact ⟨⟨coord.trans Multiplicative.ofAdd, fun x y => c x y⟩⟩

theorem empty_steps (n : ℕ) [NeZero n] :
    ∀ x y, ¬(digraph (∅ : Finset (Multiplicative (Fin n)))).Arc x y := by
  simp [arc]

end Six

end Cayley.Small

end
end Xu
