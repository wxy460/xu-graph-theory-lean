import XuGraph.Chapter04.IndexedCuts
import XuGraph.Chapter02.RootedDistances

namespace Xu.DGraph
open Finset
open scoped Classical
variable {V E : Type*} (D : DGraph V E) {x y : V}

theorem edge_subgraph_out (F : Finset E) (S : Set V) :
    (D.onEdges F).outSize S = (F.filter (D.Leaves S)).card := by
  rw [card_filter]
  exact (sum_subtype F (p := fun e => e ∈ F) (fun _ => Iff.rfl)
    (fun e => if D.Leaves S e then 1 else 0)).symm

variable [Fintype E]

noncomputable def remaining (p : D.DirectedWalk x y) : Finset E :=
  univ.filter fun e => e ∉ p.edges

theorem out_after (p : D.DirectedWalk x y) (S : Set V) :
    (D.onEdges (D.remaining p)).outSize S =
      #{e | D.Leaves S e ∧ e ∉ p.edges} := by
  rw [D.edge_subgraph_out,remaining,filter_filter]
  simp_rw [and_comm]

theorem drop_arc (p : D.DirectedWalk x y) {S : Set V} (i : x ∈ S) (j : y ∉ S) :
    (D.onEdges (D.remaining p)).outSize S < D.outSize S := by
  rw [D.out_after,outSize,← card_filter]
  apply card_lt_card
  refine ⟨fun e h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩,?_⟩
  obtain ⟨e,m,u,a,v,b,t⟩ := p.leave i j
  intro h
  have w : D.Leaves S e := by rw [Leaves,tail,head,t]; exact ⟨a,b⟩
  exact (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ _,w⟩))).2.2 m

theorem after_paths (p : D.DirectedWalk x y) (L : List (D.DirectedWalk x y))
    (nd : ((p::L).flatMap Chain.edges).Nodup) {S : Set V} (i : x ∈ S) (j : y ∉ S) :
    L.length ≤ (D.onEdges (D.remaining p)).outSize S := by
  rw [List.flatMap_cons,List.nodup_append] at nd
  rw [D.out_after]
  apply packing_bound Chain.edges L _ nd.2.1
  intro q h
  obtain ⟨e,m,u,a,v,b,t⟩ := q.leave i j
  have w : D.Leaves S e := by rw [Leaves,tail,head,t]; exact ⟨a,b⟩
  exact ⟨e,m,mem_filter.mpr ⟨mem_univ _,w,fun r =>
    nd.2.2 e r e (List.mem_flatMap.mpr ⟨q,h,m⟩) rfl⟩⟩

variable [Fintype V]

theorem path_decreases (d : x ≠ y) (p : D.DirectedWalk x y) :
    (D.onEdges (D.remaining p)).localEdge x y < D.localEdge x y := by
  obtain ⟨S,h⟩ := D.min_out_exists d
  rw [D.min_out_eq h]
  exact lt_of_le_of_lt ((D.onEdges _).localEdge_le h.1 h.2.1) (D.drop_arc p h.1 h.2.1)

theorem delete_maximal (d : x ≠ y) (p : D.DirectedWalk x y) (L : List (D.DirectedWalk x y))
    (nd : ((p::L).flatMap Chain.edges).Nodup) (m : L.length+1 = D.localEdge x y) :
    (D.onEdges (D.remaining p)).localEdge x y + 1 = D.localEdge x y := by
  obtain ⟨S,h⟩ := (D.onEdges (D.remaining p)).min_out_exists d
  have b := D.after_paths p L nd h.1 h.2.1
  rw [← (D.onEdges _).min_out_eq h] at b
  have a := D.path_decreases d p
  omega

theorem removable_path (d : x ≠ y) (h : 0 < D.localEdge x y) :
    ∃ p : D.DirectedWalk x y, p.Path ∧
      (D.onEdges (D.remaining p)).localEdge x y + 1 = D.localEdge x y := by
  obtain ⟨L,t,u,v⟩ := D.edge_realize d
  cases L with
  | nil => simp [← t] at h
  | cons p L => exact ⟨p,v p List.mem_cons_self,D.delete_maximal d p L u t⟩

end Xu.DGraph
