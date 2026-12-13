import XuGraph.Chapter06.EdgeValues
import XuGraph.Chapter05.PetersenMatches

namespace Xu.UGraph
open Set
open scoped Classical
variable {V E W F : Type*} {G : UGraph V E} {k m r : ℕ} {x y z : V} {e f : E} {c : E → Fin k}

theorem polygon_index (n : ℕ) :
    (Odd (n+3) → (cycleGraph (n+2)).chiEdge = 3) ∧
    (Even (n+3) → (cycleGraph (n+2)).chiEdge = 2) := by
  have v := two_regular_index (Wheel.simple_rim n) (cycle_regular _)
  exact ⟨fun h => v.trans ((polygon_chi n).1 h).unique,
    fun h => v.trans ((polygon_chi n).2 h).unique⟩

namespace Figure67

def pentagon (i : Fin 5) : Fin 3 := ![2,1,0,1,0] i
def pet (e : Fin 3 × Fin 5) : Fin 4 :=
  ![![2,3,0,2,0],![2,2,0,0,3],![1,1,1,1,1]] e.1 e.2

set_option synthInstance.maxSize 5000 in
theorem colors : (cycleGraph 4).EdgeColoring 3 pentagon ∧ petersen.EdgeColoring 4 pet := by
  unfold EdgeColoring EdgeAdj Inc
  decide +kernel

theorem minimum : (cycleGraph 4).chiEdge = 3 ∧ petersen.chiEdge = 4 := by
  refine ⟨(polygon_index 2).1 (by decide),le_antisymm (chiEdge_le.mpr ⟨pet,colors.2⟩) ?_⟩
  by_contra! h
  exact PetersenMatches.not_factorable
    ((petersen_girth.2.1.one_factor_iff petersen_girth.1.1 (by decide)).mpr (chiEdge_le.mp (by omega)))

theorem second : (cycleGraph 4).ClassTwo ∧ petersen.ClassTwo := by
  have a := (cycleGraph 4).regular_max (cycle_regular 4)
  have b := petersen.regular_max petersen_girth.2.1
  exact ⟨⟨Wheel.simple_rim 2,by rw [minimum.1,a]⟩,petersen_girth.1,by rw [minimum.2,b]⟩

end Figure67

end Xu.UGraph
