import XuGraph.Chapter07.BoxVertex
import XuGraph.Chapter04.IndexedCuts

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}
  {u v w : W} {D : DGraph V E} {J : DGraph W F}

namespace Boxes
variable {A B S : Finset (V × W)} {T : Finset V} {U : Finset W}

variable {P : DGraph V F}

theorem same_vertex_le [Fintype V] (h : ∀ x y, D.Arc x y → P.Arc x y) :
    D.vertexConnectivity ≤ P.vertexConnectivity := by
  apply (Chain.gap_criterion (Chain.connectivity_bound D.step)).mpr
  intro T U g
  have p : Chain.Gap D.step T U := ⟨g.left,g.right,g.disjoint,
    fun x i y j e => g.missing x i y j (h _ _ e)⟩
  exact p.bound

theorem same_vertex [Fintype V] (h : ∀ x y, D.Arc x y ↔ P.Arc x y) :
    D.vertexConnectivity = P.vertexConnectivity :=
  le_antisymm (same_vertex_le fun x y => (h x y).mp) (same_vertex_le fun x y => (h x y).mpr)

theorem same_size_le [Fintype E] [Fintype F] (s : D.Simple)
    (h : ∀ x y, D.Arc x y → P.Arc x y) (T : Set V) : D.outSize T ≤ P.outSize T := by
  have b (e : E) : ∃ f, P.ends f = D.ends e := h (D.tail e) (D.head e) ⟨e,rfl⟩
  choose f t using b
  have i : Function.Injective f := fun x y r => s.2 (by rw [← t,← t,r])
  rw [DGraph.outSize,DGraph.outSize,← card_filter,← card_filter]
  apply card_le_card_of_injOn f _ i.injOn
  intro e m
  exact mem_filter.mpr ⟨mem_univ _,by
    simpa only [DGraph.Leaves,DGraph.tail,DGraph.head,t] using (mem_filter.mp m).2⟩

theorem same_edge [Fintype E] [Fintype F] (s : D.Simple) (t : P.Simple)
    (h : ∀ x y, D.Arc x y ↔ P.Arc x y) : D.edgeConnectivity = P.edgeConnectivity := by
  have e : D.outSize = P.outSize := funext fun T => le_antisymm
    (same_size_le s (fun x y => (h x y).mp) T) (same_size_le t (fun x y => (h x y).mpr) T)
  unfold DGraph.edgeConnectivity DGraph.DirectedCut
  rw [e]

theorem bidirected (G : UGraph V E) (H : UGraph W F) (a b : V × W) :
    (G.cartesian H).symmetric.Arc a b ↔ (G.symmetric.cartesian H.symmetric).Arc a b := by
  rw [UGraph.paired_arc,G.cartesian_adj H,DGraph.cartesian_arc,G.paired_arc,H.paired_arc]

variable [Fintype V] [Fintype W] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq W]

omit [Fintype W] [Fintype F] [DecidableEq W] in
theorem equal_min (G : UGraph V E) :
    G.symmetric.minOut = G.minDegree ∧ G.symmetric.minIn = G.minDegree := by
  unfold DGraph.minOut DGraph.minIn UGraph.minDegree
  rw [show G.symmetric.outDegree = G.degree from funext fun x => (G.symmetric_degrees x).1,
      show G.symmetric.inDegree = G.degree from funext fun x => (G.symmetric_degrees x).2]
  exact ⟨rfl,rfl⟩

theorem vertex [Nontrivial V] [Nontrivial W] (s : G.Simple) (t : H.Simple)
    (c : G.Connected) (d : H.Connected) :
    (G.cartesian H).vertexConnectivity = min (min (G.vertexConnectivity*H.order)
      (H.vertexConnectivity*G.order)) (G.minDegree+H.minDegree) := by
  rw [← UGraph.symmetric_vertex,same_vertex (bidirected G H),
    directed_vertex (G.symmetric_simple s) (H.symmetric_simple t) (G.symmetric_strong.mpr c)
      (H.symmetric_strong.mpr d),G.symmetric_vertex,H.symmetric_vertex,
    (equal_min G).1,(equal_min G).2,(equal_min H).1,(equal_min H).2,min_self,
    min_comm (_ * _) (_ * _),Nat.mul_comm (UGraph.symmetric H).order,
    Nat.mul_comm (UGraph.symmetric G).order]
  rfl

end Boxes

end
end Xu
