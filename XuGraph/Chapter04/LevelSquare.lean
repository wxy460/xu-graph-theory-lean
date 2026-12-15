import XuGraph.Chapter04.LevelJobs

namespace Xu.Tiling.LevelSearch.Reduced
open Squared Finset
def unequal (b : Bands) : Bool := b.width != b.height

def Eliminated (m : ℕ) := ∀ j, 0 < j → 2*j ≤ m+1 → Enough unequal m j

variable {E : Type} [Fintype E] {R : Squared E} {m : ℕ}

theorem narrow (p : R.Perfect) (k : R.order = m) (v : Eliminated m)
    (h : R.IsSquare) (l : 2 * #R.heights ≤ m+3) : False := by
  have s := side_lt_of_square h
  obtain ⟨b,t,d,w⟩ := R.reduced_levels p k s (fun i => (s i).trans_eq h)
    (fun j a _ e => v j a (by omega))
  have x : d * b.width = d * b.height := w.wide.symm.trans (h.trans w.high)
  exact (bne_iff_ne.mp t) (by exact_mod_cast mul_left_cancel₀ w.positive.ne' x)

theorem eliminate (p : R.Perfect) (k : R.order = m) (v : Eliminated m) :
    ¬ R.IsSquare := by
  intro h
  by_cases a : 2 * #R.heights ≤ m+3
  · exact narrow p k v h a
  have b := R.height_sum
  exact narrow (R := R.swap) p k v (Eq.symm h) (by omega)

end Xu.Tiling.LevelSearch.Reduced
