import XuGraph.Chapter04.TileTransfer
import XuGraph.Chapter04.FirstFour
import XuGraph.Chapter04.PackedCounts
import XuGraph.Chapter04.FrameCounts

namespace Xu.Tiling
namespace Squared

def rectangleBounds : List (ℕ × ℕ) := table42.take 4 ++ Frame.frameBounds

theorem comparison :
    rectangleBounds = table42.take 9 ++ [(18,110381)] ∧
    table42 = table42.take 9 ++ [(18,110384)] := by decide

theorem rectangle_lower : ∀ q ∈ rectangleBounds,
    AtLeast q.1 q.2 (fun R => R.Perfect ∧ R.Simple) := by
  intro q m
  rcases List.mem_append.mp m with p|p
  · exact (first_four q p).atLeast
  obtain ⟨f,h,s⟩ := Frame.lower q p
  exact ⟨f,fun i => ⟨(h i).1,(h i).2.1⟩,s⟩

theorem rectangle_count {n k m : ℕ} (h : (n,k) ∈ rectangleBounds)
    (c : Count n m (fun R => R.Perfect ∧ R.Simple)) : k ≤ m :=
  (rectangle_lower _ h).le c

theorem square_count {n k m : ℕ} (h : (n,k) ∈ table43)
    (c : Count n m (fun R => R.Perfect ∧ R.Simple ∧ R.IsSquare)) : k ≤ m := by
  have p : AtLeast n k (fun R => R.Perfect ∧ R.Simple ∧ R.IsSquare) := Packed.lower _ h
  exact p.le c

theorem sum_bounds :
    (Frame.frameBounds.map Prod.snd).sum = 154389 ∧
    (rectangleBounds.map Prod.snd).sum = 154486 ∧ (table43.map Prod.snd).sum = 87809 := by
  decide

end Squared
end Xu.Tiling
