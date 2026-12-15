import XuGraph.Chapter04.LevelBoundary
import XuGraph.Chapter04.LevelTen
import XuGraph.Chapter04.TileCatalogue

namespace Xu.Tiling
open LevelSearch Template

namespace Ten

def examples : Fin 6 → Template 10 := fun i =>
  #v[⟨57,55,fun i => #v[⟨0,0,15⟩,⟨0,15,13⟩,⟨0,28,27⟩,⟨13,15,2⟩,⟨13,17,11⟩,⟨15,0,17⟩,⟨24,17,8⟩,⟨24,25,3⟩,⟨27,25,30⟩,⟨32,0,25⟩][i]⟩,
     ⟨65,47,fun i => #v[⟨0,0,22⟩,⟨0,22,25⟩,⟨22,0,19⟩,⟨22,19,3⟩,⟨25,19,11⟩,⟨25,30,17⟩,⟨36,19,5⟩,⟨36,24,6⟩,⟨41,0,24⟩,⟨42,24,23⟩][i]⟩,
     ⟨105,104,fun i => #v[⟨0,0,33⟩,⟨0,33,26⟩,⟨0,59,45⟩,⟨26,33,7⟩,⟨26,40,19⟩,⟨33,0,28⟩,⟨33,28,12⟩,⟨45,28,16⟩,⟨45,44,60⟩,⟨61,0,44⟩][i]⟩,
     ⟨111,98,fun i => #v[⟨0,0,41⟩,⟨0,41,57⟩,⟨41,0,26⟩,⟨41,26,15⟩,⟨56,26,11⟩,⟨56,37,4⟩,⟨57,41,3⟩,⟨57,44,54⟩,⟨60,37,7⟩,⟨67,0,44⟩][i]⟩,
     ⟨115,94,fun i => #v[⟨0,0,34⟩,⟨0,34,60⟩,⟨34,0,19⟩,⟨34,19,15⟩,⟨49,19,4⟩,⟨49,23,11⟩,⟨53,0,23⟩,⟨60,23,16⟩,⟨60,39,55⟩,⟨76,0,39⟩][i]⟩,
     ⟨130,79,fun i => #v[⟨0,0,34⟩,⟨0,34,45⟩,⟨34,0,23⟩,⟨34,23,11⟩,⟨45,23,12⟩,⟨45,35,44⟩,⟨57,0,35⟩,⟨89,35,3⟩,⟨89,38,41⟩,⟨92,0,38⟩][i]⟩][i]

set_option maxRecDepth 12000
set_option maxHeartbeats 90000000

set_option synthInstance.maxSize 2048 in
theorem correct : ∀ i, (examples i).Good := by
  unfold Good Certificate DistinctSizes GridBoxes CheckAt
  decide +kernel

theorem apart : distinguish examples := by decide +kernel

theorem joined : combine examples candidates candidates := by decide +kernel

theorem list_sizes : ((List.range 6).map fun i => (search 10 (i+1) 2).length) =
    [0,0,0,1,374,381] := by decide +kernel

theorem matching : ((candidates.product candidates).filter
    fun p => compatible p.1 p.2).length = 48 := by decide +kernel

theorem vertical {I : Type} [Fintype I] {R : Squared I} (p : R.Perfect) (k : R.order = 10)
    (t : ∀ i, (R.tile i).side < R.width) : ∃ b ∈ candidates, ∃ d, R.Projection b d := by
  obtain ⟨b,l,d,h⟩ := Squared.project_two (keep := kept) p k t
    (fun i lo hi => found i lo (by omega))
  exact ⟨b,List.contains_iff_mem.mp l,d,h⟩

theorem count : Squared.Count 10 6 (fun R => R.Perfect ∧ R.Simple) := by
  apply classify correct (by decide) apart joined
  intro R p s
  exact vertical p (by simp [Squared.order]) (Squared.side_lt_of_simple s (by simp [Squared.order]))

theorem not_square {I : Type} [Fintype I] {R : Squared I} (p : R.Perfect)
    (k : R.order = 10) : ¬ R.IsSquare := by
  intro f
  obtain ⟨b,t,d,h⟩ := vertical p k (Squared.side_lt_of_square f)
  have m : b.width ≠ b.height := (by decide +kernel : ∀ v ∈ candidates, v.width ≠ v.height) _ t
  have w : d * b.width = d * b.height := h.wide.symm.trans (f.trans h.high)
  exact m (by exact_mod_cast mul_left_cancel₀ h.positive.ne' w)

end Ten

end Xu.Tiling
