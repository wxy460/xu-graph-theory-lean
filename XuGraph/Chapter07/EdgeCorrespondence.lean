import XuGraph.Chapter07.EdgeIsomorphism
import XuGraph.Chapter01.Whitney
import XuGraph.Chapter01.Operations

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace DGraph
variable {D : DGraph V E} {K : DGraph W F}

def singleWithIsolate : DGraph (Fin 3) Unit := ⟨inferInstance,fun _ => (0,1)⟩

theorem figure73 :
    singleWithIsolate.Simple ∧ (singleArc false true).Simple ∧
    singleWithIsolate.EdgeIsomorphic (singleArc false true) ∧
    ¬singleWithIsolate.Isomorphic (singleArc false true) ∧ ¬singleWithIsolate.Connected := by
  refine ⟨⟨fun _ => (by decide : (0 : Fin 3) ≠ 1),fun _ _ _ => Subsingleton.elim _ _⟩,
    ⟨fun _ => Bool.false_ne_true,fun _ _ _ => Subsingleton.elim _ _⟩,⟨Equiv.refl _,?_⟩,
    fun h => ?_,fun h => ?_⟩
  · intro a b
    simp [singleWithIsolate,singleArc,head,tail]
  · exact (by decide : singleWithIsolate.order ≠ (singleArc false true).order) (iso_counts h).1
  · obtain ⟨e,he⟩ := endpoint_surjective h 2
    rcases e with ⟨_,_|_⟩ <;> simp [endpoint,singleWithIsolate,tail,head] at he

theorem Iso.neighbors (i : D.Iso K) (S : Set V) :
    K.outNeighbors (i.vertex '' S) = i.vertex '' (D.outNeighbors S) ∧
    K.inNeighbors (i.vertex '' S) = i.vertex '' (D.inNeighbors S) := by
  have l : ∀ a, K.tail (i.edge a) = i.vertex (D.tail a) :=
    fun a => congrArg Prod.fst (i.map_ends a)
  have r : ∀ a, K.head (i.edge a) = i.vertex (D.head a) :=
    fun a => congrArg Prod.snd (i.map_ends a)
  constructor
  · ext x
    unfold outNeighbors
    rw [Set.image_image, Set.mem_image, i.edge.surjective.exists]
    simp [outCut,Leaves,l,r]
  · ext x
    unfold inNeighbors
    rw [Set.image_image, Set.mem_image, i.edge.surjective.exists]
    simp [inCut,Enters,l,r]

theorem PointIso.neighbors (s : D.Simple) (t : K.Simple) {p : V ≃ W}
    (h : D.PointIso K p) (S : Set V) :
    K.outNeighbors (p '' S) = p '' (D.outNeighbors S) ∧
    K.inNeighbors (p '' S) = p '' (D.inNeighbors S) :=
  Iso.neighbors (D := D) (K := K) ⟨p,_,derived_ends s t h⟩ S

end DGraph

namespace UGraph

def EdgeIso (G : UGraph V E) (H : UGraph W F) (q : E ≃ F) :=
  ∀ a b, G.EdgeAdj a b ↔ H.EdgeAdj (q a) (q b)

def EdgeIsomorphic (G : UGraph V E) (H : UGraph W F) := ∃ q : E ≃ F, G.EdgeIso H q

theorem edge_iff_line : G.EdgeIsomorphic H ↔ Nonempty (G.line ≃g H.line) :=
  ⟨fun ⟨q,h⟩ => ⟨⟨q,fun {a b} => (h a b).symm⟩⟩,
    fun ⟨i⟩ => ⟨i.toEquiv,fun _ _ => i.map_rel_iff.symm⟩⟩

theorem point_iff_line [Fintype V] [Fintype W] (s : G.Simple) (t : H.Simple)
    (c : G.Connected) (d : H.Connected)
    (a : ¬(G.Claw ∧ H.Triangle ∨ G.Triangle ∧ H.Claw)) :
    G.Isomorphic H ↔ Nonempty (G.line ≃g H.line) :=
  ⟨Isomorphic.line,whitney s t c d a⟩

theorem point_iff_edge [Fintype V] [Fintype W] (s : G.Simple) (t : H.Simple)
    (c : G.Connected) (d : H.Connected)
    (a : ¬(G.Claw ∧ H.Triangle ∨ G.Triangle ∧ H.Claw)) :
    G.Isomorphic H ↔ G.EdgeIsomorphic H :=
  (point_iff_line s t c d a).trans edge_iff_line.symm

end UGraph

end
end Xu
