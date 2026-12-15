import XuGraph.Chapter04.LevelNine
import XuGraph.Chapter04.TileCatalogue

namespace Xu.Tiling
open LevelSearch Template

namespace Nine

def examples : Fin 2 → Template 9 :=
  ![⟨33,32,Figure429.pieces⟩,⟨69,61,Figure431.pieces⟩]

set_option maxRecDepth 8000
set_option maxHeartbeats 6000000

set_option synthInstance.maxSize 2048 in
theorem correct : ∀ i, (examples i).Good := by
  unfold Good Certificate DistinctSizes GridBoxes CheckAt
  decide +kernel

theorem apart : distinguish examples := by decide +kernel

theorem joined : combine examples candidates candidates := by decide +kernel

theorem list_sizes : ((List.range 6).map fun i => (search 9 (i+1) 1).length) =
    [0,0,0,8,176,33] := by decide +kernel

theorem matching : ((candidates.product candidates).filter
    fun p => compatible p.1 p.2).length = 16 := by decide +kernel

theorem vertical {I : Type} [Fintype I] {R : Squared I} (p : R.Perfect) (k : R.order = 9) :
    ∃ b ∈ candidates, ∃ d, R.Projection b d := by
  obtain ⟨b,l,d,h⟩ := Squared.project_one (keep := kept) p k
    (fun i lo hi => found i lo (by omega))
  exact ⟨b,List.contains_iff_mem.mp l,d,h⟩

theorem exhaust {I : Type} [Fintype I] {R : Squared I} (p : R.Perfect) (k : R.order = 9) :
    R.Similar Figure429.rectangle ∨ R.Similar Figure431.rectangle := by
  obtain ⟨a,av,d,h⟩ := vertical p k
  obtain ⟨b,bv,e,g⟩ := vertical (R := R.swap) p k
  obtain ⟨i,m⟩ := locate p k correct (by decide) joined av bv h g
  rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i with rfl|rfl
  · exact .inl m
  exact .inr m

theorem count : Squared.Count 9 2 (fun R => R.Perfect ∧ R.Simple) :=
  classify correct (by decide) apart joined fun _ p _ => vertical p (by simp [Squared.order])

theorem not_square {I : Type} [Fintype I] {R : Squared I} (p : R.Perfect)
    (k : R.order = 9) : ¬ R.IsSquare := by
  intro f
  obtain ⟨b,m,d,h⟩ := vertical p k
  have t : b.width ≠ b.height := (by decide : ∀ v ∈ candidates, v.width ≠ v.height) _ m
  have w : d * b.width = d * b.height := h.wide.symm.trans (f.trans h.high)
  exact t (by exact_mod_cast mul_left_cancel₀ h.positive.ne' w)

end Nine

end Xu.Tiling
