import XuGraph.Chapter07.DeletionDeck
import XuGraph.Chapter04.ConnectivityDeletion
import XuGraph.Chapter02.MarkedDeletion
import XuGraph.Chapter01.TournamentDeletion
import XuGraph.Chapter03.PlaneSubgraph
import XuGraph.Chapter01.Induced

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

theorem deletions_of_ne {R : V → V → Prop}
    (h : ∀ x y, x ≠ y → DeleteIso R x y) : SameDeletions R := by
  intro x y
  by_cases t : x = y
  · subst y;exact (PointSimilar.refl _).erase
  exact h x y t

namespace DGraph
variable {D : DGraph V E}

theorem delete_iso_iff (s : D.Simple) (a : ({x}ᶜ : Set V).Nonempty)
    (b : ({y}ᶜ : Set V).Nonempty) :
    (D.deletePoint x a).Isomorphic (D.deletePoint y b) ↔ DeleteIso D.Arc x y := by
  have i (z) (c : ({z}ᶜ : Set V).Nonempty) :
      Function.Injective (D.deletePoint z c).ends := fun _ _ eq =>
    Subtype.ext (s.2 (congrArg (Prod.map Subtype.val Subtype.val) eq))
  rw [iso_iff (i x a) (i y b)]
  refine exists_congr fun p => forall_congr' fun u => forall_congr' fun v => ?_
  exact iff_congr (D.induce_arc a u v) (D.induce_arc b (p u) (p v))

theorem delete_transitive (s : D.Simple) (t : D.VertexTransitive)
    (a : ({x}ᶜ : Set V).Nonempty) (b : ({y}ᶜ : Set V).Nonempty) :
    (D.deletePoint x a).Isomorphic (D.deletePoint y b) :=
  (delete_iso_iff s a b).mpr (t x y).erase

theorem transitive_of_balanced [Fintype V] [Fintype E] [DecidableEq V]
    (s : D.Simple) (c : D.Balanced) :
    D.VertexTransitive ↔ ∀ x y (a : ({x}ᶜ : Set V).Nonempty) (b : ({y}ᶜ : Set V).Nonempty),
      (D.deletePoint x a).Isomorphic (D.deletePoint y b) := by
  refine ⟨fun t _ _ => delete_transitive s t,fun t => ?_⟩
  have d (u : V) : countRow D.Arc u = countRow (flip D.Arc) u :=
    (out_eq_row s u).symm.trans ((c u).trans (in_eq_row s u))
  exact (deletions_iff (D.asRelation s).irrefl d).mp (deletions_of_ne fun u v k =>
    (delete_iso_iff s ⟨v,k.symm⟩ ⟨u,k⟩).mp (t u v _ _))

end DGraph

namespace UGraph

theorem delete_iso_iff (s : G.Simple) (a : ({x}ᶜ : Set V).Nonempty)
    (b : ({y}ᶜ : Set V).Nonempty) :
    (G.deletePoint x a).Isomorphic (G.deletePoint y b) ↔ DeleteIso G.Adj x y := by
  have i (z) (c : ({z}ᶜ : Set V).Nonempty) :
      Function.Injective (G.deletePoint z c).ends :=
    (restrict_simple s (Subgraph.deleteVertices G.Inc {z} c)).2
  rw [iso_iff (i x a) (i y b)]
  refine exists_congr fun p => forall_congr' fun u => forall_congr' fun v => ?_
  exact iff_congr (G.delete_adj a u v) (G.delete_adj b (p u) (p v))

theorem transitive_iff_deletions [Fintype V] (s : G.Simple) :
    G.VertexTransitive ↔ ∀ x y (a : ({x}ᶜ : Set V).Nonempty) (b : ({y}ᶜ : Set V).Nonempty),
      (G.deletePoint x a).Isomorphic (G.deletePoint y b) := by
  refine ⟨fun t x y a b => (delete_iso_iff s a b).mpr (t x y).erase,fun t => ?_⟩
  have e : flip G.Adj = G.Adj :=
    funext fun _ => funext fun _ => propext ⟨G.adj_symm,G.adj_symm⟩
  have d (u : V) : countRow G.Adj u = countRow (flip G.Adj) u := by rw [e]
  exact (deletions_iff (G.toSimpleGraph s).loopless.irrefl d).mp (deletions_of_ne fun u v k =>
    (delete_iso_iff s ⟨v,k.symm⟩ ⟨u,k⟩).mp (t u v _ _))

end UGraph

namespace LooplessRel

def orderedThree : LooplessRel (Fin 3) := ⟨(· < ·),fun i => lt_irrefl i⟩

theorem ordered_deletions :
    orderedThree.digraph.Simple ∧ SameDeletions orderedThree.digraph.Arc ∧
      ¬orderedThree.digraph.VertexTransitive := by
  have t : orderedThree.digraph.Arc = (· < ·) :=
    funext fun _ => funext fun _ => propext (orderedThree.digraph_arc _ _)
  refine ⟨orderedThree.digraph_simple,?_,?_⟩
  · rw [t]
    have a : ∀ x y : Fin 3, ∃ p : Fin 3 → Fin 3, (∀ u v, p u = p v → u = v) ∧
        p x = y ∧ ∀ u, u ≠ x → ∀ v, v ≠ x → (u < v ↔ p u < p v) := by decide +kernel
    intro x y
    obtain ⟨f,h,m,g⟩ := a x y
    exact delete_iff_perm.mpr ⟨Equiv.ofBijective f
      (Finite.injective_iff_bijective.mp fun {a b} => h a b),m,g⟩
  unfold DGraph.VertexTransitive
  rw [t]
  intro h
  obtain ⟨p,k⟩ := h 0 2
  have e : p.val 0 < p.val 1 := (p.property 0 1).mp (by decide)
  rw [k] at e
  omega

end LooplessRel

end
end Xu
