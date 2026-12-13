import XuGraph.Chapter06.EvenCover
import XuGraph.Chapter04.EdgeDisjointTrees
import XuGraph.Chapter02.CutDecomposition

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {D H : DGraph V E} {k m : ℕ}
  {x y z : V} {e a : E} {f g : E → ℤ}

namespace UGraph
variable [Fintype V] [Fintype E]

theorem SpanningTree.even_complement [DecidableEq V] {T : Finset E} (s : G.SpanningTree T) :
    ∃ A, G.EvenOn A ∧ ∀ e ∉ T, e ∈ A := by
  have r : G.SpanningForest T :=
    ⟨s.2,((G.onEdges T).connected_iff_one.mp s.1).trans
      (G.connected_iff_one.mp (G.spanning_tree_iff.mp ⟨_,s⟩)).symm⟩
  choose! f a using fun i (m : i ∉ T) => (G.fundamental_cycle r m).exists
  exact ⟨_,G.fundamental_sum s f a Tᶜ.toList (fun i => by simp) (nodup_toList _)⟩

theorem four_of_trees {S T : Finset E} (s : G.SpanningTree S) (t : G.SpanningTree T)
    (d : Disjoint S T) : G.HasNZFlow 4 := by
  obtain ⟨A,a,u⟩ := s.even_complement
  obtain ⟨B,b,v⟩ := t.even_complement
  refine four_two_even.mpr ⟨A,B,a,b,eq_univ_of_forall fun i => mem_union.mpr ?_⟩
  by_cases h : i ∈ S
  · exact Or.inr (v i (disjoint_left.mp d h))
  exact Or.inl (u i h)

theorem KEdgeConnected.four_flow (h : G.KEdgeConnected 4) : G.HasNZFlow 4 := by
  obtain ⟨F,t,d⟩ := G.edge_disjoint_trees (k := 2) h
  exact four_of_trees (t 0) (t 1) (d _ _ (by decide))

omit [Fintype V] in
theorem KEdgeConnected.cut_lower {B : Finset E} (h : G.KEdgeConnected k) (b : G.CutEdges B)
    (n : B.Nonempty) : k ≤ B.card := by
  obtain ⟨S,s⟩ := b
  obtain ⟨e,i⟩ := n
  obtain ⟨x,a,y,c,_⟩ := (s e).mp i
  rw [show B = G.cutFin S from Finset.ext fun j => (s j).trans G.mem_cutFin.symm]
  exact le_trans h (G.edge_le ⟨x,a⟩ ⟨y,c⟩)

end UGraph

end
end Xu
