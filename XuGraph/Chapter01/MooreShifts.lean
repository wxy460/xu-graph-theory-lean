import XuGraph.Chapter01.MooreSigns

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace MooreUnique

variable {V E : Type*} {G : UGraph V E} {x y z a b c : V} {d : ℕ}

variable [Fintype V] {f : V → Bool} {k : ℕ} [NeZero k]

namespace Pair

variable (C : Pair G f k)

def offset (i j : Fin k) := C.relation i j 0

theorem zero_left (j : Fin k) : C.offset 0 j = 0 := (C.axes j 0).2

theorem zero_right (i : Fin k) : C.offset i 0 = 0 := (C.axes i 0).1

theorem translates (i j : Fin k) (x : F) : C.relation i j x = x + C.offset i j := by
  by_cases hi : i = 0
  · subst i
    rw [C.zero_left,add_zero,(C.axes j x).2]
  by_cases hj : j = 0
  · subst j
    rw [C.zero_right,add_zero,(C.axes i x).1]
  exact rotation _ (fun a b => (C.rim_relation i j a b).symm) (C.moves i j hi hj) x

theorem separated (i a : Fin k) (ia : i ≠ a) :
    Function.Injective (fun j => C.offset i j - C.offset a j) := by
  intro j b e
  by_contra n
  change C.offset i j - C.offset a j = C.offset i b - C.offset a b at e
  apply C.separate i a j b 0 (C.offset i j - C.offset a j) ia n
  · rw [translates,translates,zero_add,sub_add_cancel]
  rw [translates,translates,zero_add,e,sub_add_cancel]

theorem row (i : Fin k) (hi : i ≠ 0) : Function.Injective (C.offset i) := by
  simpa [C.zero_left] using C.separated i 0 hi

theorem col (j : Fin k) (hj : j ≠ 0) : Function.Injective (fun i => C.offset i j) := by
  intro i a e
  by_contra n
  apply hj
  apply C.separated i a n
  change C.offset i j = C.offset a j at e
  simp [e,C.zero_right]

def A (i : Fin k) (x : F) := C.L.point i (C.left i x)

def B (j : Fin k) (y : F) := C.R.point j (C.right j y)

theorem edgeA (i j x y) : G.Adj (C.A i x) (C.A j y) ↔ i = j ∧ Rim x y := by
  rw [A,A,C.L.adjacent _ _ _ _ C.halves]
  by_cases e : i = j
  · subst j
    simp [C.rim_left]
  simp [e]

theorem edgeB (i j x y) : G.Adj (C.B i x) (C.B j y) ↔ i = j ∧ Across x y := by
  rw [B,B,C.R.adjacent _ _ _ _ C.halves]
  by_cases e : i = j
  · subst j
    simp [C.rim_right]
  simp [e]

theorem bridge (i j x y) : G.Adj (C.A i x) (C.B j y) ↔ x + C.offset i j = y := by
  rw [A,B,C.join,← C.translates]
  exact (C.right j).symm_apply_eq.symm

theorem injA (i j x y) (e : C.A i x = C.A j y) : i = j ∧ x = y := by
  have a : i = j := C.L.disjoint ⟨_,e⟩ ((C.L.p j).contains _)
  subst j
  exact ⟨rfl,(C.left i).injective ((C.L.p i).inj C.halves.toLocal e)⟩

theorem injB (i j x y) (e : C.B i x = C.B j y) : i = j ∧ x = y := by
  have a : i = j := C.R.disjoint ⟨_,e⟩ ((C.R.p j).contains _)
  subst j
  exact ⟨rfl,(C.right i).injective ((C.R.p i).inj C.halves.toLocal e)⟩

end Pair

end MooreUnique

end
end Xu
