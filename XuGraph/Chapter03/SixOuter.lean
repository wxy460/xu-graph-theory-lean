import XuGraph.Chapter03.GridHull
import XuGraph.Chapter03.OuterComplement

namespace Xu.Grid
open UGraph
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def sixE : Fin 8 → Fin 6 × Fin 6 := ![(0,1),(0,2),(0,5),(1,2),(2,3),(3,4),(3,5),(4,5)]
def sixP : Fin 6 → Point := ![(42,72),(160,24),(278,72),(278,180),(160,228),(42,180)]

def sixCompE : Fin 7 → Fin 6 × Fin 6 := ![(0,3),(0,4),(1,3),(1,4),(1,5),(2,4),(2,5)]
def sixCompP : Fin 6 → Point := ![(42,72),(278,72),(160,228),(160,24),(42,180),(278,180)]

theorem six_ok : test sixE sixP := by decide +kernel
theorem six_comp_ok : test sixCompE sixCompP := by decide +kernel

theorem six_pair : (graph sixE).Complements (graph sixCompE) ∧
    (graph sixE).Outerplanar ∧ (graph sixCompE).Outerplanar := by
  refine ⟨⟨simple six_ok,simple six_comp_ok,?_⟩,hull_outer six_ok ?_,hull_outer six_comp_ok ?_⟩
  · unfold Adj
    decide +kernel
  · decide +kernel
  decide +kernel

end Xu.Grid
