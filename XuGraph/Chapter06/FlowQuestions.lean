import XuGraph.Chapter06.PlaneGirth
import XuGraph.Chapter06.SplitFlow
import XuGraph.Chapter01.EulerExamples
import XuGraph.Chapter03.Subdivisions

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {D H : DGraph V E} {k m : ℕ}
  {x y z : V} {e a : E} {f g : E → ℤ}

namespace UGraph

variable [Fintype V] [Fintype E]

def HasIntegerFlow (G : UGraph V E) := ∃ D, G.IsOrientation D ∧ ∃ f, D.IntegerFlow f

def FiveFlowQuestion (G : UGraph V E) [DecidableEq V] :=
  G.Simple → G.Cubic → G.KConnected 3 → G.HasNZFlow 5

def FourFlowQuestion (G : UGraph V E) :=
  G.Simple → G.Connected → (∀ i, ¬G.Bridge i) → ¬G.ContainsSubdivision petersen → G.HasNZFlow 4

def ThreeFlowQuestion (G : UGraph V E) :=
  G.Simple → G.KEdgeConnected 4 → G.HasNZFlow 3

theorem Planar.three_question (p : G.Planar) : G.ThreeFlowQuestion := fun _ => p.three_flow

end UGraph

namespace ModObstruction
def cross : DGraph (Fin 3 ⊕ Fin 3) (Fin 3 × Fin 3) :=
  ⟨inferInstance,fun i => (.inl i.1,.inr i.2)⟩

theorem plain : cross.underlying.Simple ∧ cross.underlying.Connected ∧ cross.underlying.Cubic := by
  refine ⟨?_,UGraph.completeBipartite_connected _ _,?_⟩
  · unfold UGraph.Simple UGraph.Loop Function.Injective
    decide +kernel
  unfold UGraph.Cubic UGraph.Regular
  decide +kernel

theorem positive : cross.ModFlow 3 (fun _ => 1) ∧ (∀ _ : Fin 3 × Fin 3, 0 < (1 : ℤ) ∧
    (1 : ℤ) < 3) ∧ ¬cross.Strong := by
  refine ⟨DGraph.mod_iff.mpr (by decide +kernel),by decide,fun h => ?_⟩
  obtain ⟨i,m,_⟩ := cross.strong_iff_cut.mp h (Set.range Sum.inr)
    ⟨.inr 0,0,rfl⟩ ⟨.inl 0,by simp⟩
  obtain ⟨j,w⟩ := m
  change Sum.inr j = Sum.inl i.1 at w
  contradiction

theorem zero_class : cross.ModFlow 3 (fun _ => 3) ∧
    (∀ _ : Fin 3 × Fin 3, (3 : ℤ) ≠ 0) ∧ ¬ cross.NZMod 3 (fun _ => 3) := by
  refine ⟨DGraph.mod_iff.mpr (by decide +kernel),by decide,fun h => h.2 (0,0) (by decide)⟩

end ModObstruction

end
end Xu
