import XuGraph.Chapter01.Counting
import XuGraph.Chapter01.Degrees

namespace Xu

def oneLoop : UGraph Unit Unit := ⟨inferInstance, fun _ => s((), ())⟩

theorem oneLoop_degree : oneLoop.degree () = 2 := by
  simp [UGraph.degree, oneLoop, UGraph.loop_multiplicity]

theorem oneLoop_orientations :
    Nat.card {D // oneLoop.IsOrientation D} = 1 ∧ 2 ^ oneLoop.size ≠ (1 : ℕ) := by
  have uniq : Subsingleton (DGraph Unit Unit) :=
    ⟨fun _ _ => DGraph.ext (Subsingleton.elim _ _)⟩
  have : Nonempty {D // oneLoop.IsOrientation D} :=
    ⟨⟨_, oneLoop.orient_valid (fun _ => false)⟩⟩
  exact ⟨Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, this⟩, by simp [UGraph.size]⟩

def twoParallel : UGraph Bool Bool := ⟨inferInstance, fun _ => s(false, true)⟩

theorem twoParallel_degrees :
    twoParallel.Parallel false true ∧
    twoParallel.degree false = 2 ∧ twoParallel.degree true = 2 := by
  refine ⟨⟨by decide, rfl⟩, ?_, ?_⟩ <;>
    simp [UGraph.degree, twoParallel, UGraph.multiplicity]

def singletonGraph : UGraph Unit Empty := ⟨inferInstance, Empty.elim⟩

theorem singleton_no_pair :
    singletonGraph.Simple ∧ ¬∃ x y : Unit, x ≠ y ∧ singletonGraph.degree x = singletonGraph.degree y :=
  ⟨⟨(fun e => nomatch e), (fun e => nomatch e)⟩,
    fun ⟨x, y, h, _⟩ => h (Subsingleton.elim x y)⟩

end Xu
