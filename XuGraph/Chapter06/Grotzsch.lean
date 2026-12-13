import XuGraph.Chapter06.ColorCheck

namespace Xu.Grotzsch
open UGraph

def D : DGraph (Fin 11) (Fin 20) :=
  ⟨inferInstance,![(10,0),(0,5),(5,6),(6,1),(1,10),(4,0),(4,1),(8,10),(8,5),(9,10),(9,6),(2,0),(2,6),(3,1),(3,5),(7,2),(7,3),(7,4),(7,8),(7,9)]⟩

abbrev graph := D.underlying
def neighbors : Fin 11 → List (Fin 11) :=
  ![[10,5,4,2],[6,10,4,3],[0,6,7],[1,5,7],[0,1,7],[0,6,8,3],[5,1,9,2],[2,3,4,8,9],[10,5,7],[10,6,7],[0,1,8,9]]
def firstFit : Fin 11 → Fin 4 := ![0,0,1,1,1,2,3,0,1,1,2]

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
    [7,2,0,4,1,6,5,3,10,8,9] (k := 3) (by decide +kernel)⟩

def paper : Fin 11 → Fin 4 := ![0,0,1,2,1,1,2,0,2,1,3]

theorem paper_proper : graph.Proper 4 paper :=
  (DGraph.color_edges _).mpr (by decide +kernel)

theorem counts : graph.order = 11 ∧ graph.size = 20 ∧ graph.maxDegree = 5 ∧
    graph.degree 0 = 4 ∧ graph.degree 2 = 3 ∧ graph.degree 7 = 5 := by decide +kernel

def without : Fin 20 → Fin 11 → Fin 3 := ![
  ![0,2,1,1,1,2,0,0,1,1,0],
  ![0,0,1,1,1,0,2,0,1,1,2],
  ![0,0,1,1,1,2,2,0,1,1,2],
  ![0,0,1,2,1,1,0,0,2,2,1],
  ![0,2,1,1,1,2,0,0,1,1,2],
  ![2,1,1,2,2,1,0,0,2,1,0],
  ![2,1,1,2,1,1,0,0,2,1,0],
  ![0,0,1,2,1,1,2,0,2,1,2],
  ![0,0,1,2,1,1,2,0,1,1,2],
  ![0,0,1,2,1,1,2,0,2,1,1],
  ![0,0,1,2,1,1,2,0,2,2,1],
  ![1,0,1,1,2,0,2,0,1,1,2],
  ![2,0,1,1,1,0,1,0,2,2,1],
  ![0,2,1,2,1,1,0,0,2,2,1],
  ![0,2,1,1,1,1,0,0,2,2,1],
  ![1,0,0,1,2,0,2,0,1,1,2],
  ![0,2,1,0,1,1,0,0,2,2,1],
  ![2,1,1,2,0,1,0,0,2,1,0],
  ![0,0,1,2,1,1,2,0,0,1,2],
  ![0,0,1,2,1,1,2,0,2,0,1]]

theorem omissions : ∀ e a, a ≠ e → without e (D.tail a) ≠ without e (D.head a) := by
  decide +kernel

theorem critical : graph.Critical 4 := by
  apply Critical.of_edges (by decide) four
  · unfold NoIsolates Inc
    decide +kernel
  exact fun e => DGraph.omit_color e _ (omissions e)

end Xu.Grotzsch
