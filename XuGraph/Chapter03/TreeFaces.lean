import XuGraph.Chapter03.EulerFormula
import XuGraph.Chapter02.IntegralCycles
import XuGraph.Chapter02.TreeExchange

namespace Xu
open Set
variable {V E X : Type*} [TopologicalSpace X]

namespace DGraph
variable (D : DGraph V E)

def Embeds (X : Type*) [TopologicalSpace X] := D.underlying.Embeds X

theorem reverse_underlying [DecidableEq E] (B : Finset E) :
    (D.reverseEdges B).underlying = D.underlying := by
  apply UGraph.ext
  funext e
  by_cases i : e ∈ B <;> simp [underlying,head,tail,reverseEdges,i,Sym2.eq_swap]

theorem reverse_embeds [DecidableEq E] (B : Finset E) :
    (D.reverseEdges B).Embeds X ↔ D.Embeds X := by
  rw [Embeds,reverse_underlying,Embeds]

end DGraph

namespace UGraph
abbrev PlaneMap (G : UGraph V E) := G.PlaneGraph

namespace Representation
variable {G : UGraph V E} (R : G.Representation X)

def restrictEdges {F : Type*} (j : F ↪ E) :
    (UGraph.mk G.vertices (fun f => G.ends (j f))).Representation X where
  point := R.point
  first f := R.first (j f)
  last f := R.last (j f)
  endpoints f := R.endpoints (j f)
  curve f := R.curve (j f)
  avoids f := R.avoids (j f)
  unique e t h a u eq := (R.unique (j e) t h (j a) u eq).imp_left (fun l => j.injective l)

def onEdges (F : Finset E) : (G.onEdges F).Representation X :=
  R.restrictEdges (Function.Embedding.subtype _)

def erase (e : E) : (G.deletedEdge e).Representation X :=
  R.restrictEdges (Function.Embedding.subtype _)

end Representation

namespace Representation
variable {G : UGraph V E} (R : G.PlaneGraph) [Fintype V] [Fintype E]
  {F : Finset E}

omit [Fintype E] in
theorem tree_face (t : G.SpanningTree F) : (R.onEdges F).faceCount = 1 :=
  (R.onEdges F).forest_iff_one.mp t.2

theorem tree_face_lower (t : G.SpanningTree F) :
    (R.onEdges F).faceCount + G.size + 1 ≤ R.faceCount + G.order := by
  have h := R.euler_lower
  rw [G.connected_iff_one.mp (G.spanning_tree_iff.mp ⟨F,t⟩)] at h
  rw [R.tree_face t]
  omega

theorem tree_face_upper (t : G.SpanningTree F) :
    R.faceCount + G.order ≤ (R.onEdges F).faceCount + G.size + 1 := by
  have h := R.euler_upper
  rw [G.connected_iff_one.mp (G.spanning_tree_iff.mp ⟨F,t⟩)] at h
  rw [R.tree_face t]
  omega

theorem extra_faces (t : G.SpanningTree F) : R.faceCount = (R.onEdges F).faceCount +
    (G.size - F.card) := by
  have h := R.tree_face_lower t
  have p := R.tree_face_upper t
  have n := G.spanning_tree_size t
  have u : F.card ≤ G.size := Finset.card_le_univ _
  omega

end Representation
end UGraph
end Xu
