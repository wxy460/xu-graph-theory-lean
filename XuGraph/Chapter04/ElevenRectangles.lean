import XuGraph.Chapter04.LevelBoundary
import XuGraph.Chapter04.LevelEleven
import XuGraph.Chapter04.TileSections

namespace Xu.Tiling
open LevelSearch Template

namespace Eleven

def examples : Fin 22 → Template 11 := fun i =>
  #v[⟨97,96,fun i => #v[⟨0,0,31⟩,⟨0,31,24⟩,⟨0,55,41⟩,⟨24,31,7⟩,⟨24,38,17⟩,⟨31,0,26⟩,⟨31,26,12⟩,⟨41,38,2⟩,⟨41,40,56⟩,⟨43,26,14⟩,⟨57,0,40⟩][i]⟩,
     ⟨98,86,fun i => #v[⟨0,0,35⟩,⟨0,35,51⟩,⟨35,0,24⟩,⟨35,24,11⟩,⟨46,24,6⟩,⟨46,30,5⟩,⟨51,30,1⟩,⟨51,31,8⟩,⟨51,39,47⟩,⟨52,24,7⟩,⟨59,0,39⟩][i]⟩,
     ⟨98,95,fun i => #v[⟨0,0,25⟩,⟨0,25,22⟩,⟨0,47,48⟩,⟨22,25,3⟩,⟨22,28,19⟩,⟨25,0,28⟩,⟨41,28,12⟩,⟨41,40,7⟩,⟨48,40,5⟩,⟨48,45,50⟩,⟨53,0,45⟩][i]⟩,
     ⟨112,81,fun i => #v[⟨0,0,38⟩,⟨0,38,43⟩,⟨38,0,33⟩,⟨38,33,5⟩,⟨43,33,19⟩,⟨43,52,29⟩,⟨62,33,9⟩,⟨62,42,10⟩,⟨71,0,41⟩,⟨71,41,1⟩,⟨72,41,40⟩][i]⟩,
     ⟨177,176,fun i => #v[⟨0,0,41⟩,⟨0,41,57⟩,⟨0,98,78⟩,⟨41,0,25⟩,⟨41,25,16⟩,⟨57,25,9⟩,⟨57,34,43⟩,⟨57,77,21⟩,⟨66,0,34⟩,⟨78,77,99⟩,⟨100,0,77⟩][i]⟩,
     ⟨185,151,fun i => #v[⟨0,0,56⟩,⟨0,56,95⟩,⟨56,0,31⟩,⟨56,31,25⟩,⟨81,31,6⟩,⟨81,37,19⟩,⟨87,0,37⟩,⟨95,56,5⟩,⟨95,61,90⟩,⟨100,37,24⟩,⟨124,0,61⟩][i]⟩,
     ⟨185,168,fun i => #v[⟨0,0,41⟩,⟨0,41,42⟩,⟨0,83,85⟩,⟨41,0,40⟩,⟨41,40,1⟩,⟨42,40,43⟩,⟨81,0,36⟩,⟨81,36,4⟩,⟨85,36,32⟩,⟨85,68,100⟩,⟨117,0,68⟩][i]⟩,
     ⟨185,183,fun i => #v[⟨0,0,56⟩,⟨0,56,47⟩,⟨0,103,80⟩,⟨47,56,14⟩,⟨47,70,33⟩,⟨56,0,51⟩,⟨56,51,5⟩,⟨61,51,19⟩,⟨80,51,27⟩,⟨80,78,105⟩,⟨107,0,78⟩][i]⟩,
     ⟨187,166,fun i => #v[⟨0,0,67⟩,⟨0,67,99⟩,⟨67,0,42⟩,⟨67,42,25⟩,⟨92,42,17⟩,⟨92,59,8⟩,⟨99,67,1⟩,⟨99,68,10⟩,⟨99,78,88⟩,⟨100,59,9⟩,⟨109,0,78⟩][i]⟩,
     ⟨191,162,fun i => #v[⟨0,0,65⟩,⟨0,65,97⟩,⟨65,0,33⟩,⟨65,33,32⟩,⟨97,33,9⟩,⟨97,42,26⟩,⟨97,68,94⟩,⟨98,0,25⟩,⟨98,25,8⟩,⟨106,25,17⟩,⟨123,0,68⟩][i]⟩,
     ⟨191,177,fun i => #v[⟨0,0,39⟩,⟨0,39,49⟩,⟨0,88,89⟩,⟨39,0,29⟩,⟨39,29,10⟩,⟨49,29,19⟩,⟨49,48,40⟩,⟨68,0,48⟩,⟨89,48,27⟩,⟨89,75,102⟩,⟨116,0,75⟩][i]⟩,
     ⟨194,159,fun i => #v[⟨0,0,59⟩,⟨0,59,100⟩,⟨59,0,34⟩,⟨59,34,25⟩,⟨84,34,9⟩,⟨84,43,16⟩,⟨93,0,36⟩,⟨93,36,7⟩,⟨100,36,29⟩,⟨100,65,94⟩,⟨129,0,65⟩][i]⟩,
     ⟨194,183,fun i => #v[⟨0,0,53⟩,⟨0,53,38⟩,⟨0,91,92⟩,⟨38,53,15⟩,⟨38,68,23⟩,⟨53,0,60⟩,⟨53,60,8⟩,⟨61,60,31⟩,⟨92,60,21⟩,⟨92,81,102⟩,⟨113,0,81⟩][i]⟩,
     ⟨195,191,fun i => #v[⟨0,0,57⟩,⟨0,57,44⟩,⟨0,101,90⟩,⟨44,57,13⟩,⟨44,70,31⟩,⟨57,0,52⟩,⟨57,52,18⟩,⟨75,52,34⟩,⟨75,86,15⟩,⟨90,86,105⟩,⟨109,0,86⟩][i]⟩,
     ⟨199,169,fun i => #v[⟨0,0,64⟩,⟨0,64,105⟩,⟨64,0,31⟩,⟨64,31,33⟩,⟨95,0,29⟩,⟨95,29,2⟩,⟨97,29,27⟩,⟨97,56,8⟩,⟨105,56,19⟩,⟨105,75,94⟩,⟨124,0,75⟩][i]⟩,
     ⟨199,178,fun i => #v[⟨0,0,76⟩,⟨0,76,102⟩,⟨76,0,42⟩,⟨76,42,19⟩,⟨76,61,15⟩,⟨91,61,4⟩,⟨91,65,11⟩,⟨95,42,23⟩,⟨102,65,16⟩,⟨102,81,97⟩,⟨118,0,81⟩][i]⟩,
     ⟨205,181,fun i => #v[⟨0,0,76⟩,⟨0,76,105⟩,⟨76,0,48⟩,⟨76,48,28⟩,⟨104,48,20⟩,⟨104,68,7⟩,⟨104,75,1⟩,⟨105,75,6⟩,⟨105,81,100⟩,⟨111,68,13⟩,⟨124,0,81⟩][i]⟩,
     ⟨209,127,fun i => #v[⟨0,0,55⟩,⟨0,55,72⟩,⟨55,0,37⟩,⟨55,37,18⟩,⟨72,55,1⟩,⟨72,56,71⟩,⟨73,37,19⟩,⟨92,0,56⟩,⟨143,56,5⟩,⟨143,61,66⟩,⟨148,0,61⟩][i]⟩,
     ⟨209,144,fun i => #v[⟨0,0,59⟩,⟨0,59,85⟩,⟨59,0,33⟩,⟨59,33,26⟩,⟨85,33,7⟩,⟨85,40,47⟩,⟨85,87,57⟩,⟨92,0,40⟩,⟨132,0,77⟩,⟨132,77,10⟩,⟨142,77,67⟩][i]⟩,
     ⟨209,159,fun i => #v[⟨0,0,70⟩,⟨0,70,89⟩,⟨70,0,51⟩,⟨70,51,19⟩,⟨89,51,32⟩,⟨89,83,27⟩,⟨89,110,49⟩,⟨116,83,5⟩,⟨116,88,22⟩,⟨121,0,88⟩,⟨138,88,71⟩][i]⟩,
     ⟨209,168,fun i => #v[⟨0,0,53⟩,⟨0,53,42⟩,⟨0,95,73⟩,⟨42,53,11⟩,⟨42,64,31⟩,⟨53,0,64⟩,⟨73,64,44⟩,⟨73,108,60⟩,⟨117,0,92⟩,⟨117,92,16⟩,⟨133,92,76⟩][i]⟩,
     ⟨209,177,fun i => #v[⟨0,0,57⟩,⟨0,57,58⟩,⟨0,115,62⟩,⟨57,0,56⟩,⟨57,56,1⟩,⟨58,56,55⟩,⟨58,111,4⟩,⟨62,111,66⟩,⟨113,0,96⟩,⟨113,96,15⟩,⟨128,96,81⟩][i]⟩][i]

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 90000000

set_option synthInstance.maxSize 2048 in
theorem correct : ∀ i, (examples i).Good := by
  unfold Good Certificate DistinctSizes GridBoxes CheckAt
  decide +kernel

theorem apart : distinguish examples := by decide +kernel

theorem part0 : Report examples candidates (slice candidates 0 16) 8 4 := by
  unfold Report
  decide +kernel

theorem part16 : Report examples candidates (slice candidates 16 16) 26 13 := by
  unfold Report
  decide +kernel

theorem part32 : Report examples candidates (slice candidates 32 16) 16 8 := by
  unfold Report
  decide +kernel

theorem part48 : Report examples candidates (slice candidates 48 16) 26 13 := by
  unfold Report
  decide +kernel

theorem part64 : Report examples candidates (slice candidates 64 16) 28 14 := by
  unfold Report
  decide +kernel

theorem part80 : Report examples candidates (slice candidates 80 16) 26 13 := by
  unfold Report
  decide +kernel

theorem part96 : Report examples candidates (slice candidates 96 16) 22 11 := by
  unfold Report
  decide +kernel

theorem part112 : Report examples candidates (slice candidates 112 16) 16 8 := by
  unfold Report
  decide +kernel

theorem part128 : Report examples candidates (slice candidates 128 16) 0 0 := by
  unfold Report
  decide +kernel

theorem part144 : Report examples candidates (slice candidates 144 10) 8 4 := by
  unfold Report
  decide +kernel

theorem joined : Report examples candidates candidates 176 88 := by
  apply from_start
  apply stitch (u := 168) (v := 84) part0
  apply stitch (u := 142) (v := 71) part16
  apply stitch (u := 126) (v := 63) part32
  apply stitch (u := 100) (v := 50) part48
  apply stitch (u := 72) (v := 36) part64
  apply stitch (u := 46) (v := 23) part80
  apply stitch (u := 24) (v := 12) part96
  apply stitch (u := 8) (v := 4) part112
  apply stitch (u := 8) (v := 4) part128
  apply stitch (u := 0) (v := 0) part144
  exact finish (by decide +kernel)

theorem table_size : candidates.length = 154 := by decide +kernel

theorem vertical {I : Type} [Fintype I] {R : Squared I} (p : R.Perfect) (k : R.order = 11)
    (t : ∀ i, (R.tile i).side < R.width) : ∃ b ∈ candidates, ∃ d, R.Projection b d := by
  obtain ⟨b,l,d,h⟩ := Squared.project_two (keep := kept) p k t
    (fun i lo hi => found i lo (by omega))
  exact ⟨b,List.contains_iff_mem.mp l,d,h⟩

theorem count : Squared.Count 11 22 (fun R => R.Perfect ∧ R.Simple) := by
  apply classify correct (by decide) apart joined.1
  intro R p s
  exact vertical p (by simp [Squared.order]) (Squared.side_lt_of_simple s (by simp [Squared.order]))

theorem not_square {I : Type} [Fintype I] {R : Squared I} (p : R.Perfect)
    (k : R.order = 11) : ¬ R.IsSquare := by
  intro f
  obtain ⟨b,t,d,h⟩ := vertical p k (Squared.side_lt_of_square f)
  have m : b.width ≠ b.height := (by decide +kernel : ∀ v ∈ candidates, v.width ≠ v.height) _ t
  have w : d * b.width = d * b.height := h.wide.symm.trans (f.trans h.high)
  exact m (by exact_mod_cast mul_left_cancel₀ h.positive.ne' w)

end Eleven

end Xu.Tiling
