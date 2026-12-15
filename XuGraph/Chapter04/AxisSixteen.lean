import XuGraph.Chapter04.AxisCounts
import XuGraph.Chapter04.SixteenScanned
import XuGraph.Chapter04.SixteenClear
import XuGraph.Chapter04.SixteenOverlap

namespace Xu.Tiling
namespace LevelSearch.Reduced.Quick

def expanded (m : ℕ) (ns : List ℕ) :=
  (ns.map fun n => (selected m n).length).sum

theorem expand_cons {m n a b : ℕ} {ns : List ℕ}
    (p : (selected m n).length = a) (q : expanded m ns = b) :
    expanded m (n::ns) = a+b := by
  simpa only [expanded,List.map_cons,List.sum_cons] using congrArg₂ Nat.add p q

theorem expand_nil (m : ℕ) : expanded m [] = 0 := rfl

def inspected (m : ℕ) := expanded m (List.range' 1 ((2*m-4)/3+1))

end LevelSearch.Reduced.Quick

namespace Sixteen
open LevelSearch.Reduced.Quick

theorem examined_count : inspected 16 = 198394 :=
  expand_cons result16_1.2 <|
  expand_cons result16_2.2 <|
  expand_cons result16_3.2 <|
  expand_cons result16_4.2 <|
  expand_cons result16_5.2 <|
  expand_cons result16_6.2 <|
  expand_cons result16_7.2 <|
  expand_cons result16_8.2 <|
  expand_cons result16_9.2 <|
  expand_cons result16_10.2 <|
  expand_nil 16

theorem count : Squared.Count 16 9016 (fun R => R.Perfect ∧ R.Simple) :=
  LevelSearch.AxisIndex.nonoverlap_count (by decide) scanned cleared skipped
    (by decide) Frame.atLeast16

end Sixteen

namespace Squared

theorem first_eight : ∀ q ∈ table42.take 8,
    Count q.1 q.2 (fun R => R.Perfect ∧ R.Simple) := by
  intro q h
  change q ∈ [(9,2),(10,6),(11,22),(12,67),(13,213),(14,744),(15,2609),(16,9016)] at h
  have a : q ∈ [(9,2),(10,6),(11,22),(12,67),(13,213),(14,744),(15,2609)] ∨
      q = (16,9016) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h ⊢
    tauto
  rcases a with a | rfl
  · exact first_seven q a
  · exact Sixteen.count

end Squared
end Xu.Tiling
