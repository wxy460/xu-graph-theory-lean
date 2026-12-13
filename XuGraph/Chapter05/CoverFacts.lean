import XuGraph.Chapter05.OddComponents
import XuGraph.Chapter05.Konig

namespace Xu
open Set
variable {V E F : Type*} {G : UGraph V E} {H : UGraph V F} {S T : Set V}

theorem DGraph.matching_iff (D : DGraph V E) (M : Set E) :
    D.underlying.Matching M ↔
    (∀ e, ¬ D.Loop e) ∧ M.Nonempty ∧ ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ¬ D.EdgeAdj e f := by
  have eq (e : E) (x : V) : D.underlying.Inc e x ↔ D.Inc e x := by
    simp [underlying,UGraph.Inc,Inc,eq_comm]
  simp only [UGraph.Matching,UGraph.Loopless,UGraph.EdgeAdj,EdgeAdj,eq]
  simp only [UGraph.Loop,underlying,Sym2.mk_isDiag_iff,Loop]

namespace UGraph

theorem VertexCover.mono (h : G.VertexCover S) (s : S ⊆ T) : G.VertexCover T := by
  refine ⟨h.1,h.2.1,h.2.2.1.mono s,fun e => ?_⟩
  obtain ⟨x,i,r⟩ := h.2.2.2 e
  exact ⟨x,s i,r⟩

theorem minimal_cover_iff (h : G.VertexCover S) :
    G.MinimalCover S ↔ ∀ x ∈ S, ¬ G.VertexCover (S \ {x}) := by
  refine ⟨fun k x i m => (k.2 m diff_subset i).2 rfl,fun k => ⟨h,?_⟩⟩
  intro T r s x m
  by_contra n
  exact k x m (r.mono fun v a => ⟨s a,fun t => n ((mem_singleton_iff.mp t) ▸ a)⟩)

theorem MinimumCover.minimal [Finite V] (m : G.MinimumCover S) : G.MinimalCover S :=
  ⟨m.1,fun T t s => (eq_of_subset_of_ncard_le s (m.2 _ t)).ge⟩

theorem odd_mono [Finite V] (a : ∀ x y, G.Adj x y → H.Adj x y) (S : Set V) :
    H.oddCount S ≤ G.oddCount S := by
  have h : G.reduced ≤ H.reduced := fun x y k => ⟨k.1,a x y k.2⟩
  exact SimpleGraph.ncard_oddComponents_mono _
    (SimpleGraph.Subgraph.deleteVerts_mono' (G := G.reduced) (G' := H.reduced) S h)

theorem TutteCondition.mono [Finite V] (p : G.TutteCondition)
    (a : ∀ x y, G.Adj x y → H.Adj x y) : H.TutteCondition :=
  fun S => (odd_mono a S).trans (p S)

end UGraph
end Xu
