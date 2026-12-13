import XuGraph.Chapter06.FlowDrawings
import XuGraph.Chapter06.SixFlow

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {D H : DGraph V E} {k m : ℕ}
  {x y z : V} {e a : E} {f g : E → ℤ}

namespace FlowFigures

abbrev Edge := Fin 3 × Fin 5

def binary (e : Edge) : ℤ :=
  ![![0,-1,0,-1,-1],![0,0,-1,1,1],![1,1,1,1,0]] e.1 e.2

def ternary (e : Edge) : ℤ :=
  ![![2,1,2,1,2],![2,1,1,2,0],![0,1,1,1,1]] e.1 e.2

set_option maxHeartbeats 1000000 in
theorem pair : arrows.KFlow 2 binary ∧ arrows.KFlow 3 ternary ∧
    ∀ i, binary i ≠ 0 ∨ ternary i ≠ 0 :=
  ⟨check (by decide +kernel) (by decide +kernel),check (by decide +kernel) (by decide +kernel),
    by decide +kernel⟩

theorem sums :
    arrows.PositiveFlow 6 (fun i => binary i + 2 * ternary i) ∧
    arrows.NZFlow 6 (fun i => 3 * binary i + ternary i) ∧
    ∃ i, binary i + 2 * ternary i = 5 ∧ 3 * binary i + ternary i = 5 := by
  obtain ⟨f,g,s⟩ := pair
  have a := f.combine_nz g (by decide) s
  have b := g.combine_nz f (by decide) (fun i => (s i).symm)
  refine ⟨⟨a.1,by decide +kernel⟩,?_,(1,3),by decide⟩
  have eq : (fun i => 3 * binary i + ternary i) = (fun i => ternary i + (↑(3 : ℕ) : ℤ) * binary i) :=
    funext fun _ => add_comm _ _
  rw [eq]
  exact b

end FlowFigures

end
end Xu
