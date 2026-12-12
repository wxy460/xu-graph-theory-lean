import XuGraph.Chapter01.Graphs
import Mathlib.Topology.Path
import Mathlib.Topology.Instances.Real.Lemmas

namespace Xu

structure RelationalStructure (V : Type*) where
  vertices : Nonempty V
  relation : Set (V × V)

variable {V E : Type*}

def DGraph.relation (D : DGraph V E) : RelationalStructure V :=
  ⟨D.vertices, Set.range D.ends⟩

abbrev Plane := ℝ × ℝ

structure DGraph.Drawing (D : DGraph V E) where
  point : V ↪ Plane
  curve : ∀ e, Path (point (D.tail e)) (point (D.head e))

structure UGraph.Drawing (G : UGraph V E) where
  point : V ↪ Plane
  first : E → V
  last : E → V
  endpoints : ∀ e, s(first e, last e) = G.ends e
  curve : ∀ e, Path (point (first e)) (point (last e))

inductive Labels (V E : Type*) where
  | vertices (vertex : V ↪ String)
  | edges (edge : E ↪ String)
  | both (vertex : V ↪ String) (edge : E ↪ String)

abbrev DGraph.Labelled (D : DGraph V E) := D.Drawing × Labels V E

abbrev UGraph.Labelled (G : UGraph V E) := G.Drawing × Labels V E

theorem DGraph.identical (D H : DGraph V E) : D = H ↔ D.ends = H.ends :=
  ⟨fun h => congrArg DGraph.ends h, DGraph.ext⟩

theorem UGraph.identical (G H : UGraph V E) : G = H ↔ G.ends = H.ends :=
  ⟨fun h => congrArg UGraph.ends h, UGraph.ext⟩

end Xu
