import XuGraph.Chapter06.Vizing
import XuGraph.Chapter06.EdgeConventions

namespace Xu.UGraph
open Finset
open scoped Classical
variable {V E W F : Type*} {G : UGraph V E} {k m r : ℕ} {x y z : V} {e f : E} {c : E → Fin k}
open Alternation
variable {S T : Set E} {i j : Fin k} {a b : V} {p : G.Walk a b}
variable {g : E} {u v w : V} {d : E → Fin k} {U : Set V}

theorem EdgeColorable.precompose {H : UGraph V F} (h : G.EdgeColorable k) (j : F → E)
    (inj : Function.Injective j) (r : ∀ f, H.ends f = G.ends (j f)) : H.EdgeColorable k := by
  obtain ⟨c,p⟩ := h
  refine ⟨c ∘ j,?_⟩
  rintro e f ⟨d,x,u,v⟩
  rw [Inc,r] at u v
  exact p _ _ ⟨inj.ne d,x,u,v⟩

theorem deleted_lower [Finite E] (G : UGraph V E) (e : E) :
    G.chiEdge ≤ (G.deletedEdge e).chiEdge + 1 := by
  let n := (G.deletedEdge e).chiEdge
  obtain ⟨c,p⟩ := (G.deletedEdge e).chiEdge_spec.1
  let d (f : E) : Fin (n+1) := if h : f = e then Fin.last n else (c ⟨f,h⟩).castSucc
  refine chiEdge_le.mpr ⟨d,?_⟩
  rintro a b ⟨i,x,u,v⟩
  unfold d
  split_ifs with s t t
  · exact (i (s.trans t.symm)).elim
  · exact (Fin.castSucc_ne_last _).symm
  · exact Fin.castSucc_ne_last _
  exact (Fin.castSucc_injective _).ne
    (p ⟨a,s⟩ ⟨b,t⟩ ⟨fun q => i (congrArg Subtype.val q),x,u,v⟩)

variable [Fintype V] [Fintype E] [DecidableEq V]

theorem top_on_edges (G : UGraph V E) (S : Finset E) : (G.onEdges S).maxDegree ≤ G.maxDegree := by
  refine sup'_le (univ_nonempty_iff.mpr G.vertices) _ ?_
  intro v _
  have m : G.degreeOn S v = (G.onEdges S).degree v :=
    sum_subtype _ (p := fun i => i ∈ S) (fun _ => Iff.rfl) (fun e => multiplicity v (G.ends e))
  rw [← m]
  exact (sum_le_sum_of_subset (subset_univ _)).trans (G.degree_top v)

theorem minimal_edge_index [Nonempty E] (G : UGraph V E) :
    ∃ S : Finset E, S.Nonempty ∧ (G.onEdges S).chiEdge = G.chiEdge ∧
      (G.onEdges S).maxDegree ≤ G.maxDegree ∧
      ∀ f : S, ((G.onEdges S).deletedEdge f).chiEdge + 1 = G.chiEdge := by
  let P := {S : Finset E | G.chiEdge ≤ (G.onEdges S).chiEdge}
  have p : P.Nonempty := by
    refine ⟨univ,chiEdge_le.mpr ?_⟩
    exact ((G.onEdges univ).chiEdge_spec.1).precompose (fun e => ⟨e,mem_univ _⟩)
      (fun _ _ h => congrArg Subtype.val h) (fun _ => rfl)
  obtain ⟨S,m,u⟩ := (Set.toFinite P).exists_minimal p
  have a : (G.onEdges S).chiEdge = G.chiEdge :=
    le_antisymm (chiEdge_le.mpr (G.chiEdge_spec.1.precompose Subtype.val Subtype.val_injective
      (fun _ => rfl))) m
  refine ⟨S,?_,a,G.top_on_edges S,?_⟩
  · by_contra n
    have b : IsEmpty S := ⟨fun e => n ⟨_,e.property⟩⟩
    exact not_isEmpty_of_nonempty E (G.edge_zero.mp (a.symm.trans ((G.onEdges S).edge_zero.mpr b)))
  intro f
  let H := G.onEdges S
  let T := S.erase f.val
  have t : (G.onEdges T).chiEdge < G.chiEdge := by
    by_contra! b
    exact (notMem_erase _ _) (u (show T ∈ P from b) (erase_subset _ _) f.property)
  have le : (H.deletedEdge f).chiEdge ≤ (G.onEdges T).chiEdge := by
    refine chiEdge_le.mpr ((G.onEdges T).chiEdge_spec.1.precompose
      (fun g => ⟨g.val.val,mem_erase.mpr ⟨fun q => g.property (Subtype.ext q),g.val.property⟩⟩)
      (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun i : T => i.val) h))) (fun _ => rfl))
  exact (Nat.succ_le_of_lt (le.trans_lt t)).antisymm (a.symm.le.trans (H.deleted_lower f))

theorem minimal_edge_gap (h : G.maxDegree+1 < G.chiEdge) :
    ∃ S : Finset E, ∃ f : S, (G.onEdges S).chiEdge = G.chiEdge ∧
      ((G.onEdges S).deletedEdge f).chiEdge = G.chiEdge-1 ∧
      G.maxDegree+1 < (G.onEdges S).chiEdge ∧ (G.onEdges S).maxDegree+1 ≤ G.maxDegree+1 := by
  haveI : Nonempty E := not_isEmpty_iff.mp fun p => by rw [G.edge_zero.mpr p] at h;omega
  obtain ⟨S,⟨e,m⟩,a,b,t⟩ := G.minimal_edge_index
  have q := t ⟨e,m⟩
  exact ⟨S,⟨e,m⟩,a,by omega,by omega,Nat.succ_le_succ b⟩

end Xu.UGraph
