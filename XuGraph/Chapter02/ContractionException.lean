import XuGraph.Chapter02.ArcContraction

namespace Xu
open Finset

theorem UGraph.only_tree {V E : Type*} [Fintype V] [Fintype E] (G : UGraph V E)
    (c : G.Connected) (n : G.size + 1 = G.order) : G.treeCount = 1 := by
  have pos := G.treeCount_pos.mpr c
  obtain ⟨T,t⟩ := card_pos.mp pos
  apply card_eq_one.mpr
  have f (F : Finset E) (h : F ∈ G.spanningTrees) : F = univ := by
    have eq := G.spanning_size (G.tree_as_forest (G.trees_mem.mp h))
    rw [G.connected_iff_one.mp c,← n] at eq
    exact eq_univ_of_card F (Nat.add_right_cancel eq)
  exact ⟨univ,eq_singleton_iff_unique_mem.mpr ⟨f T t ▸ t,f⟩⟩

namespace ContractionExample

def triangle : DGraph (Fin 3) (Fin 3) := ⟨inferInstance,![(0,1),(0,2),(1,2)]⟩

theorem admissible : triangle.Simple ∧ triangle.Tournament := by
  unfold DGraph.Simple DGraph.Tournament DGraph.Loop UGraph.Complete UGraph.Simple
    UGraph.Loop Function.Injective UGraph.Adj
  decide

def contracted := triangle.contractArc (admissible.1.1 0)

def simplified := contracted.deleteArc ⟨2,by decide⟩

theorem after_merging :
    contracted.Parallel ⟨1,by decide⟩ ⟨2,by decide⟩ ∧ simplified.Simple ∧
      ∀ u v, simplified.Arc u v ↔ contracted.Arc u v := by
  unfold DGraph.Parallel DGraph.Simple DGraph.Loop Function.Injective DGraph.Arc
  decide +kernel

theorem triangle_count : triangle.treeCount = 3 := by
  rw [triangle.tournament_trees admissible.2 (by decide)]
  decide

theorem deletion_count : (triangle.deleteArc 0).treeCount = 1 := by
  let D := triangle.deleteArc 0
  have a : ∀ x : Fin 3, x ≠ 2 → D.Arc x 2 := by unfold DGraph.Arc;decide
  have r (x : Fin 3) : Relation.ReflTransGen D.Adj x 2 := by
    by_cases eq : x = 2
    · rw [eq]
    exact .single (.inl (a x eq))
  apply D.underlying.only_tree _ (by decide)
  apply D.connected_underlying.mp
  exact fun i j => (r i).trans (Relation.ReflTransGen.symmetric
    (r := D.Adj) (fun _ _ h => Or.symm h) (r j))

theorem contraction_count : contracted.treeCount = 2 := by
  have eq : triangle.treeCount = contracted.treeCount + (triangle.deleteArc 0).treeCount :=
    triangle.deletion_contraction (admissible.1.1 0)
  rw [triangle_count,deletion_count] at eq
  omega

theorem simplified_count : simplified.treeCount = 1 := by
  apply simplified.underlying.only_tree _ (by decide)
  have h : ∀ u v, u ≠ v → simplified.Adj u v := by
    unfold DGraph.Adj DGraph.Arc
    decide +kernel
  apply simplified.connected_underlying.mp
  intro u v
  by_cases eq : u = v
  · rw [eq]
  exact .single (h u v eq)

theorem count_fails : triangle.Connected ∧
    triangle.treeCount ≠ simplified.treeCount + (triangle.deleteArc 0).treeCount := by
  rw [triangle_count,simplified_count,deletion_count]
  exact ⟨triangle.connected_underlying.mpr (triangle.underlying.complete_connected admissible.2),
    by decide⟩

end ContractionExample
end Xu
