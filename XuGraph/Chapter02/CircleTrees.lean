import XuGraph.Chapter02.TreeCounts
import XuGraph.Chapter02.ForestExamples
import XuGraph.Chapter01.Bridges
import XuGraph.Chapter01.MooreExamples

namespace Xu.UGraph
open Finset
variable {V E : Type*} (G : UGraph V E) [Fintype V] [Fintype E] [DecidableEq E]

theorem erased_connected (c : G.Connected) (e : E) (h : ¬G.Bridge e) :
    (G.onEdges (univ.erase e)).Connected := by
  have conn : (G.deletedEdge e).Connected := by
    rw [connected_iff_one]
    rw [Bridge,G.connected_iff_one.mp c] at h
    exact le_antisymm (not_lt.mp h) (G.deletedEdge e).components_pos
  intro x y
  exact Relation.ReflTransGen.mono (r := (G.deletedEdge e).Adj)
    (fun _ _ ⟨f,z⟩ => ⟨⟨f.val,mem_erase.mpr ⟨f.property,mem_univ _⟩⟩,z⟩) (conn x y)

theorem trees_by_erasing (c : G.Connected) (n : G.size = G.order)
    (no : ∀ e, ¬G.Bridge e) : G.spanningTrees = univ.image univ.erase := by
  ext S
  rw [trees_mem,SpanningTree,tree_size,size,Fintype.card_coe,mem_image]
  constructor
  · rintro ⟨_,sz⟩
    have h : Sᶜ.card = 1 := by
      rw [card_compl]
      change G.size - S.card = 1
      rw [n]
      change S.card + 1 = G.order at sz
      omega
    obtain ⟨e,m⟩ := card_eq_one.mp h
    refine ⟨e,mem_univ _,?_⟩
    ext x
    have z : x ∉ S ↔ x = e := by rw [← mem_compl,m,mem_singleton]
    simp [← z]
  rintro ⟨e,_,rfl⟩
  exact ⟨G.erased_connected c e (no e),(card_erase_add_one (mem_univ e)).trans
    (card_univ.trans n)⟩

theorem cycle_trees (n : ℕ) : (cycleGraph n).treeCount = n+1 := by
  have c := (cycleGraph n).diameter_finite.mp (by rw [cycle_diameter];simp)
  have d : (cycleGraph n).EvenGraph := fun x => by rw [cycle_regular n x];decide
  rw [treeCount,trees_by_erasing _ c rfl (even_no_bridge _ d),card_image_of_injOn univ.erase_injOn,
    card_univ,Fintype.card_fin]

end Xu.UGraph
