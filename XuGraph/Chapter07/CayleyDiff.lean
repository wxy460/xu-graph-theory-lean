import XuGraph.Chapter07.CayleyColor
import XuGraph.Chapter01.Cube

namespace Xu
open Finset
open scoped Classical
noncomputable section

namespace Cayley
variable {Γ Λ : Type*} [Group Γ] [Group Λ] {x y z : Γ} {S T : Finset Γ} {m n : ℕ}

namespace Difference
open scoped symmDiff

local instance subsetGroup (n : ℕ) : CommGroup (Finset (Fin n)) where
  mul x y := x ∆ y
  one := ∅
  inv x := x
  mul_assoc := symmDiff_assoc
  one_mul := bot_symmDiff
  mul_one := symmDiff_bot
  inv_mul_cancel := symmDiff_self
  mul_comm := symmDiff_comm

def steps (n k : ℕ) : Finset (Finset (Fin n)) := univ.filter fun s => s.card = k

theorem not_one (n : ℕ) (h : 0 < m) : 1 ∉ steps n m := by
  change (∅ : Finset (Fin n)) ∉ _
  simp [steps,ne_of_lt h]

theorem nonempty (h : m ≤ n) : (steps n m).Nonempty := by
  exact ⟨univ.map (Fin.castLEEmb h),mem_filter.mpr ⟨mem_univ _,by simp⟩⟩

theorem inverse (n k : ℕ) : invSet (steps n k) = steps n k := by
  ext x
  rw [mem_invSet]
  rfl

theorem is_diff (n : ℕ) (h : 0 < m) :
    graph (steps n m) (not_one _ h) (inverse _ _) = diffGraph n m := by
  ext x y
  change (digraph (steps n m)).Arc x y ↔ (diffGraph n m).Adj x y
  rw [arc,diff_distance h]
  simp only [steps,mem_filter,mem_univ,true_and]
  rfl

def cubeCayley (n : ℕ) : graph (steps n 1) (not_one n (by decide)) (inverse n 1) ≃g cube n :=
  (is_diff n (m := 1) (by decide)).symm ▸ cubeIso n

theorem diff_transitive (n : ℕ) (h : 0 < m) : PointTransitive (diffGraph n m).Adj := by
  rw [← is_diff n h]
  exact transitive (steps n m)

theorem cube_transitive (n : ℕ) : PointTransitive (cube n).Adj := by
  intro x y
  let i := cubeCayley n
  obtain ⟨a,rfl⟩ := i.surjective x
  obtain ⟨b,rfl⟩ := i.surjective y
  obtain ⟨p,h⟩ := transitive (steps n 1) a b
  refine ⟨relGroupIso (R := (digraph (steps n 1)).Arc) (S := (cube n).Adj) i.toEquiv
    (fun _ _ => i.map_rel_iff.symm) p,?_⟩
  change i.toEquiv (p.val (i.toEquiv.symm (i.toEquiv a))) = i.toEquiv b
  rw [Equiv.symm_apply_apply,h]

end Difference

end Cayley

end
end Xu
