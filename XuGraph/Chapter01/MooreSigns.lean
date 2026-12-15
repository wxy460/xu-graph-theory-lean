import XuGraph.Chapter01.MooreMatch

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace MooreUnique

variable {V E : Type*} {G : UGraph V E} {x y z a b c : V} {d : ℕ}

variable [Fintype V] {f : V → Bool} {k : ℕ}

theorem mirror (e : F ≃ F) (h : ∀ x y, Rim x y → Across (e x) (e y)) (x y : F) :
    Rim x y ↔ Across (e x) (e y) := by
  have a : (univ.filter (Rim x)).image e = univ.filter (Across (e x)) := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro i m
      obtain ⟨z,hz,rfl⟩ := mem_image.mp m
      exact mem_filter.mpr ⟨mem_univ _,h _ _ (mem_filter.mp hz).2⟩
    rw [card_image_of_injective _ e.injective]
    exact (by decide : ∀ x y : F, #(univ.filter (Across y)) ≤ #(univ.filter (Rim x))) x (e x)
  have t := SetLike.ext_iff.mp a (e y)
  simpa using t

namespace Pair

variable (C : Pair G f k)

theorem swap_right (i j x y) : Across (C.M i j x) (C.M i j y) ↔ Rim x y :=
  (mirror _ (C.flips i j) x y).symm

theorem swap_left (i j x y) : Rim (C.M i j x) (C.M i j y) ↔ Across x y := by
  have h := C.swap_right i j x y
  rw [across_iff,ne_eq,Equiv.apply_eq_iff_eq] at h
  rw [across_iff]
  by_cases e : x = y
  · subst y
    have v := (by decide : ∀ t : F, ¬ Rim t t) (C.M i j x)
    exact iff_of_false v (by simp)
  simp [← h,e]

variable [NeZero k]

def left (i : Fin k) : F ≃ F := (C.M 0 0).trans (C.M i 0).symm

def right (j : Fin k) : F ≃ F := C.M 0 j

def relation (i j : Fin k) : F ≃ F := (C.left i).trans ((C.M i j).trans (C.right j).symm)

theorem rim_left (i x y) : Rim (C.left i x) (C.left i y) ↔ Rim x y := by
  rw [← C.swap_right i 0]
  simp only [left,Equiv.trans_apply,Equiv.apply_symm_apply,C.swap_right]

theorem rim_right (i x y) : Rim (C.right i x) (C.right i y) ↔ Across x y := C.swap_left _ _ _ _

theorem rim_relation (i j x y) : Rim (C.relation i j x) (C.relation i j y) ↔ Rim x y := by
  rw [← C.swap_right 0 j]
  simp only [relation,right,Equiv.trans_apply,Equiv.apply_symm_apply,C.swap_right,C.rim_left]

theorem axes (i : Fin k) (x : F) : C.relation i 0 x = x ∧ C.relation 0 i x = x := by
  simp [relation,left,right]

theorem separate (i a j b : Fin k) (x y : F) (ia : i ≠ a) (jb : j ≠ b)
    (e : C.relation i j x = C.relation a j y) :
    C.relation i b x ≠ C.relation a b y := by
  simp only [relation,Equiv.trans_apply,ne_eq,Equiv.apply_eq_iff_eq] at e ⊢
  exact C.rectangle _ _ _ _ _ _ ia jb e

theorem moves (i j : Fin k) (hi : i ≠ 0) (hj : j ≠ 0) (x : F) : C.relation i j x ≠ x := by
  have t := C.separate i 0 0 j x x hi hj.symm ((C.axes i x).1.trans (C.axes 0 x).1.symm)
  rwa [(C.axes j x).2] at t

end Pair

theorem rotation (e : F → F) (h : ∀ x y, Rim x y ↔ Rim (e x) (e y))
    (m : ∀ i, e i ≠ i) (x : F) : e x = x + e 0 := by
  have aux : ∀ a b c d e : F, Rim a b → Rim b c → Rim c d → Rim d e → Rim e a →
      a ≠ 0 → b ≠ 1 → c ≠ 2 → d ≠ 3 → e ≠ 4 →
      b=1+a ∧ c=2+a ∧ d=3+a ∧ e=4+a := by decide +kernel
  obtain ⟨b,c,d,u⟩ := aux _ _ _ _ _ ((h 0 1).mp (by decide)) ((h 1 2).mp (by decide))
    ((h 2 3).mp (by decide)) ((h 3 4).mp (by decide)) ((h 4 0).mp (by decide))
    (m _) (m _) (m _) (m _) (m _)
  fin_cases x
  · exact (zero_add (e 0)).symm
  · exact b
  · exact c
  · exact d
  exact u

end MooreUnique

end
end Xu
