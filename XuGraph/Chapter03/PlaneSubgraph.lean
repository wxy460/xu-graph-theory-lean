import XuGraph.Chapter03.EntireBoundary
import XuGraph.Chapter01.BlockSets

namespace Xu.UGraph
open Set
noncomputable section
variable {V E X : Type*} {G : UGraph V E}

theorem restrict_simple (s : G.Simple) (H : Subgraph G.Inc) : (G.restrict H).Simple := by
  constructor
  · intro e m
    apply s.1 e.val
    rw [Loop,← G.restrict_ends H e]
    exact Sym2.IsDiag.map m
  intro e f eq
  apply Subtype.ext
  apply s.2
  rw [← G.restrict_ends H e,← G.restrict_ends H f,eq]

theorem restrict_complete (s : G.Simple) (H : Subgraph G.Inc) (a : G.Full H)
    (h : ∀ x ∈ H.verts, ∀ y ∈ H.verts, x ≠ y → G.Adj x y) :
    (G.restrict H).Complete :=
  ⟨restrict_simple s H,fun x y n => G.full_adj H a x y
    (h _ x.property _ y.property (fun e => n (Subtype.ext e)))⟩

namespace Representation
variable [TopologicalSpace X] (R : G.Representation X) (H : Subgraph G.Inc)

def restrict : (G.restrict H).Representation X where
  point := (Function.Embedding.subtype _).trans R.point
  first e := ⟨R.first e, H.closed e.property (by rw [Inc,← R.endpoints e.val];simp)⟩
  last e := ⟨R.last e, H.closed e.property (by rw [Inc,← R.endpoints e.val];simp)⟩
  endpoints e := by
    apply Sym2.map.injective Subtype.val_injective
    rw [G.restrict_ends]
    exact R.endpoints e.val
  curve e := R.curve e
  avoids e t h v := R.avoids e t h v
  unique e t h f u m := (R.unique e.val t h f.val u m).imp_left Subtype.ext

theorem restrict_sub : (R.restrict H).carrier ⊆ R.carrier := by
  rintro z (⟨v,rfl⟩|m)
  · exact R.vertex_mem v.val
  obtain ⟨i,t,rfl⟩ := mem_iUnion.mp m
  exact R.edge_mem i.val t

end Representation

theorem Planar.restrict (p : G.Planar) (H : Subgraph G.Inc) : (G.restrict H).Planar := by
  obtain ⟨R⟩ := p
  exact ⟨R.restrict H⟩

theorem Planar.onEdges (p : G.Planar) (F : Finset E) : (G.onEdges F).Planar := by
  obtain ⟨R⟩ := p
  exact ⟨R.onEdges F⟩

theorem Planar.erase (p : G.Planar) (e : E) : (G.deletedEdge e).Planar := by
  obtain ⟨R⟩ := p
  exact ⟨R.erase e⟩

namespace Representation
variable (R : G.PlaneGraph) (H : Subgraph G.Inc) (U : R.Face)

def largerFace : (R.restrict H).Face := U.parent (R.restrict_sub H)

theorem touches_restrict (v : H.verts) (a : R.touches U v) :
    (R.restrict H).touches (R.largerFace H U) v :=
  closure_mono (U.subset_parent (R.restrict_sub H)) a

end Representation

theorem complete_edge_number [Fintype V] [Fintype E] (h : G.Complete) :
    2 * G.size = G.order * (G.order - 1) := by
  classical
  rw [← G.handshaking]
  simp [G.complete_degree h,order]

theorem complete_planar_le [Fintype V] [Fintype E] (p : G.Planar) (h : G.Complete) :
    G.order ≤ 4 := by
  by_contra! high
  have b := p.edges h.1 (by omega)
  have eq := complete_edge_number h
  obtain ⟨k,t⟩ := Nat.exists_eq_add_of_le (show 5 ≤ G.order from high)
  rw [t] at b eq
  rw [show 5 + k - 1 = 4 + k by omega] at eq
  nlinarith

end
end Xu.UGraph
