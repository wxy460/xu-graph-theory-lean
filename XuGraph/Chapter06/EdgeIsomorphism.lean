import XuGraph.Chapter06.EdgeIndex
import XuGraph.Chapter01.WhitneyStars
import XuGraph.Chapter02.AlkaneModels

namespace Xu.UGraph
open Set
open scoped Classical
variable {V E W F : Type*} {G : UGraph V E} {k m r : ℕ} {x y z : V} {e f : E} {c : E → Fin k}

variable {H : UGraph W F}

theorem Iso.edge_colorable (i : G.Iso H) : G.EdgeColorable k ↔ H.EdgeColorable k := by
  rw [edge_line,edge_line]
  constructor
  · rintro ⟨a⟩
    exact ⟨a.comp i.line.symm.toHom⟩
  rintro ⟨a⟩
  exact ⟨a.comp i.line.toHom⟩

theorem Iso.index (i : G.Iso H) : G.chiEdge = H.chiEdge := by
  unfold chiEdge
  exact congrArg sInf (Set.ext fun _ => i.edge_colorable)

variable [Fintype V] [Fintype W] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq W]

theorem Iso.top_degree (i : G.Iso H) : G.maxDegree = H.maxDegree := by
  apply le_antisymm
  · refine Finset.sup'_le (Finset.univ_nonempty_iff.mpr G.vertices) _ ?_
    intro x _
    rw [← iso_degree i x]
    exact H.degree_top _
  refine Finset.sup'_le (Finset.univ_nonempty_iff.mpr H.vertices) _ ?_
  intro y _
  obtain ⟨x,rfl⟩ := i.vertex.surjective y
  rw [iso_degree i]
  exact G.degree_top _

theorem Isomorphic.first_iff (i : G.Isomorphic H) (g : G.Simple) (h : H.Simple) :
    G.ClassOne ↔ H.ClassOne := by
  obtain ⟨p⟩ := i
  rw [ClassOne,ClassOne,p.index,p.top_degree,and_iff_right g,and_iff_right h]

end Xu.UGraph
