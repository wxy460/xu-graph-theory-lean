import XuGraph.Chapter02.TreeListing
import XuGraph.Chapter02.Figure217
import XuGraph.Chapter02.RootedDistances
import XuGraph.Chapter01.Isomorphisms

namespace Xu
open Finset Matrix

namespace Figure217
open MatrixExamples

def trees := TreeListing.enumerate six 0 5

set_option maxHeartbeats 2000000 in
theorem sixty_six : trees.length = 66 := by decide +kernel

theorem all_trees :
    (trees.map List.toFinset).toFinset = six.underlying.spanningTrees :=
  TreeListing.exhaustive six 0 (k := 5) (by decide) (sixty_six.trans tree_count.symm)

theorem no_repeats : (trees.map List.toFinset).Nodup := TreeListing.distinct _ _ _

end Figure217

namespace Figure218

def graph : DGraph (Fin 4) (Fin 6) :=
  ⟨inferInstance,![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]⟩

theorem tournament : graph.Tournament := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · change ∀ i, ¬graph.tail i = graph.head i
    decide +kernel
  · unfold Function.Injective
    decide +kernel
  unfold UGraph.Adj
  decide +kernel

theorem connected : graph.Connected := by
  apply graph.connected_underlying.mpr
  intro x y
  by_cases e : x = y
  · subst y;exact .refl
  exact .single (tournament.2 x y e)

theorem tree_count : graph.treeCount = 16 := by
  have h := graph.cofactor_trees connected 0 0
  have eq : Cofactor.value (graph.incidence * graph.incidenceᵀ) 0 0 = 16 := by
    rw [Cofactor.value,adjugate_fin_succ_eq_det_submatrix,det_fin_three]
    decide +kernel
  exact_mod_cast h.symm.trans eq

def trees := TreeListing.enumerate graph 0 3

theorem sixteen : trees.length = 16 := by decide +kernel

theorem all_trees :
    (trees.map List.toFinset).toFinset = graph.underlying.spanningTrees :=
  TreeListing.exhaustive graph 0 (k := 3) (by decide) (sixteen.trans tree_count.symm)

theorem no_repeats : (trees.map List.toFinset).Nodup := TreeListing.distinct _ _ _

end Figure218
end Xu
