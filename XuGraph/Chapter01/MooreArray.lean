import XuGraph.Chapter01.MooreShifts

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace MooreUnique

variable {V E : Type*} {G : UGraph V E} {x y z a b c : V} {d : ℕ}

set_option maxHeartbeats 2000000 in
theorem linear (p : F → F) (h : p 0 = 0) (a : Function.Injective p)
    (b : Function.Injective (fun i => p i - i)) (j : F) : p j = p 1 * j := by
  have check : ∀ a b c d : F, let f : F → F := ![0,a,b,c,d]
      (∀ i j, f i = f j → i = j) → (∀ i j, f i - i = f j - j → i = j) →
      ∀ j, f j = f 1 * j := by decide +kernel
  have e : p = ![0,p 1,p 2,p 3,p 4] := by
    funext i
    fin_cases i
    · exact h
    all_goals rfl
  rw [e] at a b ⊢
  exact check _ _ _ _ (fun _ _ t => a t) (fun _ _ t => b t) j

namespace Pair

variable [Fintype V] {f : V → Bool} (C : Pair G f 5)

def columns : F ≃ F :=
  (Equiv.ofBijective (C.offset 1)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨C.row 1 (by decide),rfl⟩)).symm

theorem first_row (j : F) : C.offset 1 (C.columns j) = j := C.columns.symm_apply_apply _

theorem columns_zero : C.columns 0 = 0 := C.row 1 (by decide)
  ((C.first_row 0).trans (C.zero_right _).symm)

def rows : F ≃ F :=
  (Equiv.ofBijective (fun i => C.offset i (C.columns 1))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨C.col _ (fun e => (by decide : (1 : F) ≠ 0)
        (C.columns.injective (e.trans C.columns_zero.symm))),rfl⟩)).symm

theorem first_col (i : F) : C.offset (C.rows i) (C.columns 1) = i := C.rows.symm_apply_apply _

theorem product (i j : F) : C.offset (C.rows i) (C.columns j) = i*j := by
  have b := C.first_col i
  by_cases h : C.rows i = 0
  · rw [h,C.zero_left] at b ⊢
    rw [← b]
    exact (by decide : ∀ j : F, 0 = 0*j) j
  by_cases a : C.rows i = 1
  · rw [a,C.first_row] at b ⊢
    rw [← b]
    exact (by decide : ∀ j : F, j = 1*j) j
  have sep : Function.Injective (fun t : F => C.offset (C.rows i) (C.columns t) - t) := by
    intro t u e
    apply C.columns.injective
    apply C.separated (C.rows i) 1 a
    simp only [C.first_row]
    exact e
  have q := linear (fun t => C.offset (C.rows i) (C.columns t))
    (by simp only [C.columns_zero,C.zero_right]) ((C.row _ h).comp C.columns.injective) sep j
  simpa only [b] using q

end Pair

end MooreUnique

end
end Xu
