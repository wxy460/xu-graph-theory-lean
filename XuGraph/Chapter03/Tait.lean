import XuGraph.Chapter03.PrismExample
import XuGraph.Chapter03.PrismThree
import XuGraph.Chapter03.GrinbergExample
import XuGraph.Chapter03.GrinbergThree
import XuGraph.Chapter03.TutteThree
import XuGraph.Chapter03.HerschelThree
import XuGraph.Chapter03.PlaneExamples
import XuGraph.Chapter01.Cartesian
import XuGraph.Chapter01.WalkExamples

namespace Xu
open UGraph

def TaitCounterexample {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (G : UGraph V E) := G.Simple ∧ G.Cubic ∧ G.ThreeConnected ∧ G.Planar ∧ G.NonHamiltonian

def TaitLowerBound : Prop := ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  (G : UGraph V E), TaitCounterexample G → 38 ≤ G.order

namespace Grid

def shrinkTutte (i : Fin 46) : Fin 4 := ⟨i.val / 15, by omega⟩

theorem tutte_skeleton : ∀ a b, (∃ i : Fin 6,
    ((graph tutteE).ends ⟨i.val + 63,by omega⟩).map shrinkTutte = s(a,b)) ↔ a ≠ b := by
  decide +kernel

def shrinkPrism (i : Fin 38) : Fin 5 × Fin 2 :=
  if i.val < 15 then (4,0) else if i.val < 30 then (1,0)
  else if h : i.val < 33 then (![(0,0),(3,0),(2,0)] ⟨i.val-30,by omega⟩)
  else (⟨i.val-33,by omega⟩,1)

theorem prism_skeleton : ∀ a b, (∃ i : Fin 15,
    ((graph prismE).ends ⟨i.val + 42,by omega⟩).map shrinkPrism = s(a,b)) ↔
    ((cycleGraph 4).cartesian (pathGraph 1)).Adj a b := by
  simp only [UGraph.Adj]
  decide +kernel

theorem tutte_counter : TaitCounterexample (graph tutteE) ∧ (graph tutteE).order = 46 :=
  ⟨⟨tuttePlanar.1,tutteCubic,tutteThree,tuttePlanar.2.planar,tutte_nonhamiltonian⟩,rfl⟩

theorem grinberg_counter : TaitCounterexample (graph grinbergE) ∧ (graph grinbergE).order = 46 :=
  ⟨⟨grinbergPlanar.1,grinbergCubic,grinbergThree,grinbergPlanar.2.planar,grinberg_nonhamiltonian⟩,rfl⟩

theorem prism_counter : TaitCounterexample (graph prismE) ∧ (graph prismE).order = 38 :=
  ⟨⟨prismPlanar.1,prismCubic,prismThree,prismPlanar.2.planar,prism_nonhamiltonian⟩,rfl⟩

theorem herschel_three : Hamilton.herschel.ThreeConnected := herschel_eq ▸ herschelThree

theorem smaller_planar : (graph isolateE).Simple ∧ (graph isolateE).Planar ∧
    (graph isolateE).order < Hamilton.herschel.order ∧ (graph isolateE).NonHamiltonian :=
  ⟨isolatePlanar.1,isolatePlanar.2.planar,by decide,
    fun h => isolated ((graph isolateE).hamilton_connected h)⟩

end Grid
end Xu
