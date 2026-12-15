import XuGraph.Chapter07.GrayReduction

namespace Xu
open Finset
open scoped Classical
section
namespace Flags.Cubic
variable {V W A B E : Type} {G : UGraph V E} {R : V → W → Prop} {F : V → V → Prop}
  {x y z u v : V} {a b : W} {i j k m n : ℕ}

namespace ArrayNine

def residue (i j : Nine) : ℕ := (i.2.val+i.1.val*j.1.val+j.2.val) % 3

def meets (i j : Nine) := residue i j = 0

instance : DecidableRel meets := fun i j => inferInstanceAs (Decidable (residue i j = 0))

def keys : List Nine := (List.finRange 3).flatMap fun r => (List.finRange 3).map (r,·)

theorem all_keys : (∀ i : Nine, i ∈ keys) ∧ keys.Nodup ∧ keys.length = 9 := by decide +kernel

theorem rows : ∀ i : Nine, #{j | meets i j} = 3 := by decide +kernel

theorem transpose : ∀ i j : Nine, residue i j = residue j i := by
  intro i j
  unfold residue
  rw [Nat.mul_comm i.1.val]
  omega

theorem swap : Dual meets :=
  ⟨Equiv.refl _,Equiv.refl _,fun i j => by simp only [meets,Equiv.refl_apply,transpose i j]⟩

theorem correspondence {K : Type} [Group K] {c : K} (h : orderOf c = 3)
    (i j : Nine) : nineEdge c i j ↔ meets i j := by
  rw [nineEdge,← orderOf_dvd_iff_pow_eq_one,h,Nat.dvd_iff_mod_eq_zero]
  exact Iff.rfl

theorem sizes : (diagram meets).order = 18 ∧ (diagram meets).Simple ∧ (diagram meets).Regular 3 := by
  refine ⟨by simp [UGraph.order,Nine],simple _,regular rows ?_⟩
  intro j
  change #{i | meets i j} = 3
  exact (show ({i | meets i j} : Finset Nine) = ({i | meets j i} : Finset Nine) from
    Finset.ext fun i => by simp only [mem_filter,meets,transpose i j]).symm ▸ rows j

end ArrayNine

end Flags.Cubic

end
end Xu
