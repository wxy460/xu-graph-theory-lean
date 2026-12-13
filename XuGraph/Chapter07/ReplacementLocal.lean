import XuGraph.Chapter07.ReplacementLabels
import XuGraph.Chapter01.LineObstructions
import XuGraph.Chapter01.Rotation
import XuGraph.Chapter04.ConnectivityExamples

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}
  {u v w : W} {D : DGraph V E} {J : DGraph W F}

namespace Replacement

def clique (V : Type*) [Nonempty V] := UGraph.asGraph (⊤ : SimpleGraph V)

theorem clique_adj [Nonempty V] : (clique V).Adj x y ↔ x ≠ y :=
  UGraph.asGraph_adj _ x y

theorem is_clique (V : Type*) [Nonempty V] : (clique V).Complete :=
  ⟨UGraph.asGraph_simple _,fun _ _ => clique_adj.mpr⟩

namespace Figure725

def factor : SimpleGraph (Fin 6) where
  Adj i j := i.val % 3 ≠ j.val % 3
  symm := fun _ _ h => Ne.symm h
  loopless := ⟨fun _ h => h rfl⟩

def small := UGraph.asGraph factor

def neighbors (i : Fin 6) := (List.finRange 6).filter fun j => i.val % 3 ≠ j.val % 3

theorem local_edges (i j : Fin 6) : small.Adj i j ↔ j ∈ neighbors i := by
  rw [small,UGraph.asGraph_adj]
  change (_ ≠ _) ↔ _
  simp [neighbors]

theorem four (i : Fin 6) : (neighbors i).length = 4 := by revert i;decide +kernel

theorem local_regular : small.Regular 4 := by
  intro i
  rw [← small.lastSet_card (UGraph.asGraph_simple _)]
  have h : small.lastSet i = (neighbors i).toFinset := by
    ext j
    simp [UGraph.lastSet,local_edges]
  have n : (neighbors i).Nodup := (List.nodup_finRange _).filter _
  rw [h,List.toFinset_card_of_nodup n,four]

theorem at_vertex [Fintype V] [Fintype E] [DecidableEq V] (P : Ports G (Fin 6)) (s : ∀ e, ¬G.Loop e) (x : V) (i : Fin 6) :
    (graph P small).degree (x,i) = 5 ∧
    (∀ j, (graph P small).Adj (x,i) (x,j) ↔ j ∈ neighbors i) ∧
    ∃! q : V × Fin 6, x ≠ q.1 ∧ (graph P small).Adj (x,i) q := by
  refine ⟨product_regular P small local_regular _,fun j =>
    (restricts P small s x).trans (local_edges i j),next P (x,i),
    ⟨external P s (x,i),(adj P small _ _).mpr (.inr rfl)⟩,?_⟩
  rintro q ⟨d,a⟩
  exact ((adj P small _ _).mp a |>.resolve_left fun h => d h.1).symm

end Figure725

end Replacement

end
end Xu
