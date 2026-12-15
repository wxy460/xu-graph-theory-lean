import XuGraph.Chapter04.TwelveRectangles
import XuGraph.Chapter04.FirstThree

namespace Xu.Tiling.Squared

theorem thirteen {I : Type} [Fintype I] {R : Squared I} (h : R.IsSquare) (p : R.Perfect) :
    13 ≤ R.order := by
  have l := twelve h p
  have a : R.order ≠ 12 := fun u => Twelve.not_square p u h
  omega

theorem first_four : ∀ q ∈ table42.take 4,
    Count q.1 q.2 (fun R => R.Perfect ∧ R.Simple) := by
  intro q h
  change q ∈ [(9,2),(10,6),(11,22),(12,67)] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact Nine.count
  · exact Ten.count
  · exact Eleven.count
  · exact Twelve.count

end Xu.Tiling.Squared

namespace Xu.Tiling
namespace Twelve

open LevelSearch Template

theorem same_frame :
    (examples 10).width = 162 ∧ (examples 10).height = 142 ∧
    (examples 11).width = 162 ∧ (examples 11).height = 142 := by
  decide +kernel

theorem two_minima :
    (∀ i, 3 ≤ ((examples 10).piece i).s) ∧ (∃ i, ((examples 10).piece i).s = 3) ∧
    (∀ i, 1 ≤ ((examples 11).piece i).s) ∧ (∃ i, ((examples 11).piece i).s = 1) := by
  decide +kernel

theorem not_similar :
    ¬ ((examples 10).rectangle (correct 10) (by decide)).Similar
      ((examples 11).rectangle (correct 11) (by decide)) := by
  intro h
  obtain ⟨s,e⟩ := proportions h
  have no : ∀ v, (examples 10).agrees (examples 11) v = false := by decide +kernel
  rw [no] at e
  contradiction

theorem mismatched : ∃ a ∈ candidates, ∃ b ∈ candidates,
    a.width = 162 ∧ a.height = 142 ∧ b.height = 162 ∧ b.width = 142 ∧
    ¬ compatible a b := by
  let a := candidates[57]'(by rw [table_size]; decide)
  let b := candidates[471]'(by rw [table_size]; decide)
  refine ⟨a,List.getElem_mem _,b,List.getElem_mem _,?_⟩
  unfold a b
  decide +kernel

def second : Template 12 := examples 1

theorem four_corners :
    second.width = 99 ∧ second.height = 96 ∧
    (∃ i, (second.piece i).x = 31 ∧ (second.piece i).y = 0) ∧
    (∃ i, (second.piece i).r = 58 ∧ (second.piece i).y = 0) ∧
    (∃ i, (second.piece i).r = 58 ∧ (second.piece i).b = 41) ∧
    (∃ i, (second.piece i).x = 31 ∧ (second.piece i).b = 41) := by
  decide +kernel

theorem crossed :
    (second.piece 8).x = 32 ∧ (second.piece 8).y = 40 ∧ (second.piece 8).s = 12 ∧
    31 < (second.piece 8).x ∧ (second.piece 8).r < 58 ∧
    (second.piece 8).y < 41 ∧ 41 < (second.piece 8).b := by
  decide +kernel

theorem simple_but_corners :
    (second.rectangle (correct 1) (by decide)).Simple ∧
    ¬ CornerTest second.piece second.width second.height := by
  refine ⟨(Template.certified (correct 1) (by decide)).2,?_⟩
  unfold CornerTest
  decide +kernel

end Twelve

end Xu.Tiling
