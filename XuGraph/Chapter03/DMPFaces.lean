import XuGraph.Chapter03.BranchFaces
import XuGraph.Chapter03.OuterReduction
import XuGraph.Chapter03.GridHull

namespace Xu.UGraph
open Set
variable {V E : Type*} {G : UGraph V E}

def BoardLayout (G : UGraph V E) := G.PlaneGraph

theorem board_iff (G : UGraph V E) : Nonempty G.BoardLayout ↔ G.Planar := Iff.rfl

theorem suppress_iff [Finite V] [Finite E] (s : G.Simple) (x : V) (n : ∃ v, v ≠ x)
    (a b : {w // w ≠ x}) (d : a ≠ b) (p : G.Adj x a.val) (q : G.Adj x b.val)
    (c : ∀ y, G.Adj x y → y = a.val ∨ y = b.val) :
    (G.smooth x n a b).Planar ↔ G.Planar := by
  classical
  letI := Fintype.ofFinite (G.offVertex x n).verts
  letI := Fintype.ofFinite (G.offVertex x n).edges
  refine ⟨G.planar_of_smooth x n s a b c,fun h => ?_⟩
  have k := restrict_simple s (G.offVertex x n)
  by_cases m : (G.dropVertex x n).Adj a b
  · exact (h.restrict (G.offVertex x n)).add_parallel k.1 m
  exact (G.smooth_minor x n a b p q (add_simple k d m)).planar h

theorem reject_dense [Fintype V] [Fintype E] [DecidableEq V] (s : G.Simple)
    (h : (3 ≤ G.order ∧ 3 * G.order - 6 < G.size) ∨ 5 < G.minDegree) : G.Nonplanar := by
  intro p
  rcases h with ⟨n,m⟩|k
  · have := p.edges s n
    omega
  exact k.not_ge (p.min_degree s)

namespace Representation
variable {H B : Subgraph G.Inc} (T : (G.restrict H).PlaneGraph)

def Admissible := ∃ R : G.PlaneGraph, R.restrict H = T

def Drawable (B : Subgraph G.Inc) (U : T.Face) :=
  ∀ v : H.verts, v.val ∈ G.contact H B → T.touches U v

def places (B : Subgraph G.Inc) := {U : T.Face | T.Drawable B U}

variable {T} [Finite V] [Finite E]

theorem Admissible.drawable (a : T.Admissible) (b : G.IsBranch H B) :
    (T.places B).Nonempty := by
  obtain ⟨R,rfl⟩ := a
  obtain ⟨U,_,_,k⟩ := R.branch_in_face H b
  exact ⟨U,k⟩

theorem not_admissible (b : G.IsBranch H B) (k : T.places B = ∅) : ¬ T.Admissible :=
  fun a => (a.drawable b).ne_empty k

end Representation
end Xu.UGraph
