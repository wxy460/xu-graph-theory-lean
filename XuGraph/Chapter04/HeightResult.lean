import XuGraph.Chapter04.ThirteenResult
import XuGraph.Chapter04.CheckHeight14
import XuGraph.Chapter04.CheckHeight15
import XuGraph.Chapter04.CheckHeight16

namespace Xu.Tiling
namespace LevelSearch.Reduced

def expanded (m : ℕ) (ns : List ℕ) :=
  (ns.map fun n => (graphs m n).length).sum

theorem expand_cons {m n a b : ℕ} {ns : List ℕ}
    (p : (graphs m n).length = a) (q : expanded m ns = b) :
    expanded m (n::ns) = a+b := by
  simpa only [expanded,List.map_cons,List.sum_cons] using congrArg₂ Nat.add p q

theorem expand_nil (m : ℕ) : expanded m [] = 0 := rfl

def examined (m : ℕ) := expanded m (List.range' 1 ((m+1)/2))

theorem heights_count :
    examined 14 = 8277 ∧ examined 15 = 57925 ∧ examined 16 = 158937 :=
  ⟨(expand_cons result14_1.2 <|
    expand_cons result14_2.2 <|
    expand_cons result14_3.2 <|
    expand_cons result14_4.2 <|
    expand_cons result14_5.2 <|
    expand_cons result14_6.2 <|
    expand_cons result14_7.2 <|
    expand_nil 14),
   (expand_cons result15_1.2 <|
    expand_cons result15_2.2 <|
    expand_cons result15_3.2 <|
    expand_cons result15_4.2 <|
    expand_cons result15_5.2 <|
    expand_cons result15_6.2 <|
    expand_cons result15_7.2 <|
    expand_cons result15_8.2 <|
    expand_nil 15),
   (expand_cons result16_1.2 <|
    expand_cons result16_2.2 <|
    expand_cons result16_3.2 <|
    expand_cons result16_4.2 <|
    expand_cons result16_5.2 <|
    expand_cons result16_6.2 <|
    expand_cons result16_7.2 <|
    expand_cons result16_8.2 <|
    expand_nil 16)⟩

end LevelSearch.Reduced

namespace Squared
open LevelSearch.Reduced

theorem seventeen {I : Type} [Fintype I] {R : Squared I} (h : R.IsSquare) (p : R.Perfect) :
    17 ≤ R.order := by
  have q := fourteen h p
  have a : R.order ≠ 14 := fun u => eliminate p u avoid14 h
  have b : R.order ≠ 15 := fun u => eliminate p u avoid15 h
  have c : R.order ≠ 16 := fun u => eliminate p u avoid16 h
  omega

end Squared
end Xu.Tiling
