import XuGraph.Chapter06.TotalPairs
import XuGraph.Chapter06.EightCharges
import XuGraph.Chapter06.FourColorTheorem

namespace Xu.UGraph
open Set
open scoped Classical
variable {V E W F : Type*} {G : UGraph V E} {k m r : ℕ} {x y z : V} {e f : E} {c : E → Fin k}

theorem Planar.total_index {V E : Type} [Fintype V] [Fintype E] {G : UGraph V E}
    (p : G.Planar) (l : G.Loopless) : G.TotalIndexBound :=
  (MapFour.points G p l).four_total

theorem ClassOne.four_total [Fintype V] [Fintype E] [DecidableEq V] (h : G.ClassOne)
    (a : G.Colorable 4) : G.chiTotal ≤ G.maxDegree + 2 :=
  (ClassOne.total_iff h).mp a.four_total h.1

theorem ClassTwo.four_total [Fintype V] [Fintype E] [DecidableEq V] (h : G.ClassTwo)
    (a : G.Colorable 4) : G.chiTotal ≤ G.maxDegree + 3 :=
  h.total_iff.mp a.four_total

theorem ClassOne.planar_total {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {G : UGraph V E} (h : G.ClassOne) (p : G.Planar) : G.chiTotal ≤ G.maxDegree + 2 :=
  h.four_total (MapFour.points G p h.1.1)

theorem Planar.eight_total {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {G : UGraph V E} (p : G.Planar) (s : G.Simple) (d : 8 ≤ G.maxDegree) :
    G.chiTotal ≤ G.maxDegree + 2 :=
  (p.eight s d).planar_total p

end Xu.UGraph
