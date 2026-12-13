import XuGraph.Chapter06.ColorCheck

namespace Xu.Chvatal
open UGraph

def D : DGraph (Fin 12) (Fin 24) :=
  ⟨inferInstance,![(0,1),(1,2),(2,3),(3,0),(4,5),(6,7),(8,9),(10,11),(0,4),(0,11),(1,5),(1,6),(2,7),(2,8),(3,9),(3,10),(4,7),(5,10),(6,9),(8,11),(4,8),(5,9),(6,10),(7,11)]⟩

abbrev graph := D.underlying
def neighbors : Fin 12 → List (Fin 12) :=
  ![[1,3,4,11],[0,2,5,6],[1,3,7,8],[2,0,9,10],[5,0,7,8],[4,1,10,9],[7,1,9,10],[6,2,4,11],[9,2,11,4],[8,3,6,5],[11,3,5,6],[10,0,8,7]]
def firstFit : Fin 12 → Fin 4 := ![0,1,0,1,1,0,0,2,2,3,2,1]

theorem valid : ∀ x y, y ∈ neighbors x ↔ graph.Adj x y := by
  unfold Adj
  decide +kernel

theorem simple : graph.Simple := by
  unfold Simple Loop Function.Injective
  decide +kernel

set_option synthInstance.maxSize 1024 in
theorem no_triangle : graph.NoTriangle :=
  ColorCheck.triangle_free neighbors valid (by decide +kernel)

theorem proper : graph.Proper 4 firstFit :=
  (DGraph.color_edges _).mpr (by decide +kernel)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem four : graph.HasChromaticNumber 4 :=
  has_chi_succ.mpr ⟨⟨firstFit,proper⟩,ColorCheck.reject neighbors (fun x y => (valid x y).mp)
    [0,1,2,3,4,5,7,6,9,8,10,11] (k := 3) (by decide +kernel)⟩

theorem counts : graph.order = 12 ∧ graph.size = 24 ∧ graph.Regular 4 := by
  unfold Regular
  decide +kernel

end Xu.Chvatal
