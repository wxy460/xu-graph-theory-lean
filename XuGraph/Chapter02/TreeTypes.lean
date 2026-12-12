import XuGraph.Chapter02.FigureTrees
import XuGraph.Chapter01.IteratedLine

namespace Xu
open Finset

namespace DGraph
variable {V W E F : Type*} [DecidableEq V] [DecidableEq W] [Fintype V] [Fintype W]
    [Fintype E] [Fintype F] {D : DGraph V E} {H : DGraph W F}

def degreePairs (G : DGraph V E) := univ.image (fun x => (G.outDegree x,G.inDegree x))

theorem Iso.degree_pairs (p : D.Iso H) : D.degreePairs = H.degreePairs := by
  have eq (x) : (D.outDegree x,D.inDegree x) =
      (H.outDegree (p.vertex x),H.inDegree (p.vertex x)) := by
    ext
    · unfold outDegree
      rw [← p.edge.sum_comp]
      refine sum_congr rfl fun e _ => if_congr ?_ rfl rfl
      simp [tail,p.map_ends]
    unfold inDegree
    rw [← p.edge.sum_comp]
    refine sum_congr rfl fun e _ => if_congr ?_ rfl rfl
    simp [head,p.map_ends]
  ext t
  simp only [degreePairs,mem_image,mem_univ,true_and]
  exact ⟨fun ⟨x,e⟩ => ⟨p.vertex x,(eq x).symm.trans e⟩,fun ⟨y,e⟩ =>
    ⟨p.vertex.symm y,(eq _).trans (by rwa [p.vertex.apply_symm_apply])⟩⟩

end DGraph

namespace Figure218

def edges : Fin 16 → Finset (Fin 6) :=
  ![{0,1,2},{1,3,5},{2,4,5},{0,3,4},
    {0,1,5},{1,2,3},{1,2,4},{0,2,5},
    {2,3,5},{1,4,5},{0,3,5},{0,4,5},
    {0,2,3},{2,3,4},{1,3,4},{0,1,4}]

def group : Fin 16 → Fin 8 := ![0,1,2,3,4,5,5,5,6,6,7,6,4,5,5,4]

def representative : Fin 8 → Fin 16 := ![0,1,2,3,4,5,8,10]

def rename : Fin 16 → Fin 4 → Fin 4 :=
  ![![0,1,2,3],![0,1,2,3],![0,1,2,3],![0,1,2,3],
    ![0,1,2,3],![0,1,2,3],![0,1,3,2],![0,3,1,2],
    ![0,1,2,3],![1,0,2,3],![0,1,2,3],![1,2,0,3],
    ![0,2,3,1],![1,0,3,2],![1,0,2,3],![0,2,1,3]]

def tree (i : Fin 16) := graph.onEdges (edges i)

theorem numbered :
    univ.image edges = graph.underlying.spanningTrees ∧ Function.Injective edges := by
  rw [← all_trees]
  unfold Function.Injective
  decide +kernel

theorem each_tree (i : Fin 16) : graph.underlying.SpanningTree (edges i) := by
  rw [← graph.underlying.trees_mem,← numbered.1]
  exact mem_image_of_mem _ (mem_univ _)

theorem naming : ∀ i, Function.Injective (rename i) ∧
    ∀ x y, (tree i).Arc x y ↔
      (tree (representative (group i))).Arc (rename i x) (rename i y) := by
  unfold Function.Injective DGraph.Arc
  decide +kernel

theorem to_representative (i : Fin 16) :
    (tree i).Isomorphic (tree (representative (group i))) := by
  have inj : Function.Injective graph.ends := by unfold Function.Injective;decide +kernel
  have simple (j : Fin 16) : Function.Injective (tree j).ends := inj.comp Subtype.val_injective
  have b := Fintype.bijective_iff_injective_and_card (rename i)
  exact (DGraph.iso_iff (simple _) (simple _)).mpr
    ⟨Equiv.ofBijective (rename i) (b.mpr ⟨(naming i).1,rfl⟩),(naming i).2⟩

theorem pair_certificates :
    Function.Injective (fun c => (tree (representative c)).degreePairs) ∧
      ∀ c, group (representative c) = c := by
  unfold Function.Injective
  decide +kernel

theorem iso_iff (i j : Fin 16) : (tree i).Isomorphic (tree j) ↔ group i = group j := by
  have a := to_representative i
  have b := to_representative j
  constructor
  · intro h
    obtain ⟨p⟩ := a.symm.trans (h.trans b)
    exact pair_certificates.1 p.degree_pairs
  intro e
  rw [e] at a
  exact a.trans b.symm

theorem eight_classes :
    (∀ c : Fin 8, graph.underlying.SpanningTree (edges (representative c))) ∧
    (∀ c d : Fin 8, (tree (representative c)).Isomorphic (tree (representative d)) ↔ c = d) ∧
    ∀ S, graph.underlying.SpanningTree S →
      ∃! c : Fin 8, (graph.onEdges S).Isomorphic (tree (representative c)) := by
  refine ⟨fun _ => each_tree _,fun c d => by rw [iso_iff,pair_certificates.2,pair_certificates.2],?_⟩
  intro S h
  rw [← graph.underlying.trees_mem,← numbered.1] at h
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact ⟨group i,to_representative i,fun c a =>
    (pair_certificates.2 c).symm.trans ((iso_iff i _).mp a).symm⟩

end Figure218
end Xu
