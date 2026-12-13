import XuGraph.Chapter06.GrotzschMinimum

namespace Xu.Grotzsch
open UGraph.PentagonFrame

def corner : Fin 5 → Fin 11 := ![10,0,5,6,1]

def twin : Fin 5 → Fin 11 := ![4,8,2,3,9]

def trial (i : Fin 5) : Fin 11 → ℕ :=
  place 1 (fun j => (palette i j).val+1) (fun j => if i = j then 0 else (palette i j).val+1)

set_option maxHeartbeats 1000000 in
theorem trial_spec : ∀ i,
    (∀ x, trial i x = 0 ↔ x = twin i) ∧ (∀ x, trial i x ≤ 3) ∧
    (∀ x y, graph.Adj x y → trial i x ≠ trial i y) ∧
    (∀ z : Fin 3, ∃ y, graph.Adj (twin i) y ∧ trial i y = z.val+1) ∧
    trial i (corner i) = 1 ∧ trial i 7 = 1 := by
  simp_rw [← valid]
  decide +kernel

end Xu.Grotzsch
