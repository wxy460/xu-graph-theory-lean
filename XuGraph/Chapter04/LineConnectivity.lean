import XuGraph.Chapter04.ConnectivityExamples
import XuGraph.Chapter04.WordConnectivity

namespace Xu
open Finset
open scoped Classical
variable {V E : Type*} {n d : ℕ}

namespace DGraph
variable (D : DGraph V E) [Fintype E]

theorem edge_lt_size [Nonempty E] : D.edgeConnectivity ≤ D.size - 1 := by
  cases subsingleton_or_nontrivial V with
  | inl h => rw [D.edge_subsingleton];omega
  | inr h =>
    obtain ⟨a⟩ := ‹Nonempty E›
    obtain ⟨y,m⟩ := exists_ne (D.head a)
    apply (D.edge_le (x := D.head a) (S := {D.head a}) rfl (show y ∉ _ from m)).trans
    rw [outSize,← card_filter,size,← card_univ,← card_erase_of_mem (mem_univ a)]
    apply card_le_card
    intro e i
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    rintro rfl
    exact (mem_filter.mp i).2.2 rfl

theorem line_connectivity [Nonempty E] : D.edgeConnectivity ≤ D.line.vertexConnectivity := by
  apply (Chain.gap_criterion D.edge_lt_size).mpr
  intro A B g
  let S := D.head '' (A : Set E)
  have miss (e) (i : e ∈ B) : D.tail e ∉ S := by
    rintro ⟨a,j,u⟩
    exact g.missing a j e i (D.line_arc.mpr u)
  obtain ⟨a,i⟩ := g.left
  obtain ⟨b,j⟩ := g.right
  have h := D.edge_le (x := D.head a) (S := S) ⟨a,i,rfl⟩ (miss b j)
  rw [outSize,← card_filter] at h
  have sub : univ.filter (D.Leaves S) ⊆ (A ∪ B)ᶜ := by
    intro e c
    obtain ⟨u,v⟩ := (mem_filter.mp c).2
    exact mem_compl.mpr (fun m => (mem_union.mp m).elim
      (fun r => v ⟨e,r,rfl⟩) (fun r => miss e r u))
  have c := h.trans (card_le_card sub)
  rw [card_compl,card_union_of_disjoint g.disjoint] at c
  have w := card_le_univ (A ∪ B)
  rw [card_union_of_disjoint g.disjoint] at w
  omega

theorem loop_upper [DecidableEq V] {a : E} (h : D.Loop a) :
    D.edgeConnectivity ≤ D.outDegree (D.tail a) - 1 := by
  cases subsingleton_or_nontrivial V with
  | inl t => rw [D.edge_subsingleton];omega
  | inr t =>
    obtain ⟨y,m⟩ := exists_ne (D.tail a)
    apply (D.edge_le (x := D.tail a) (S := {D.tail a}) rfl (show y ∉ _ from m)).trans
    rw [outSize,outDegree,← card_filter,← card_filter,
      ← card_erase_of_mem (show a ∈ univ.filter (fun e => D.tail e = D.tail a) from
        mem_filter.mpr ⟨mem_univ a,rfl⟩)]
    apply card_le_card
    intro e i
    obtain ⟨u,v⟩ := (mem_filter.mp i).2
    refine mem_erase.mpr ⟨?_,mem_filter.mpr ⟨mem_univ _,u⟩⟩
    rintro rfl
    exact v (Eq.symm h)

end DGraph

theorem StrongDigraph.iterate_connectivity (X : StrongDigraph) (n : ℕ) :
    X.graph.vertexConnectivity ≤ (X.iterate n).graph.vertexConnectivity := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    exact (ih.trans (X.iterate n).graph.vertex_edge).trans (X.iterate n).graph.line_connectivity

theorem kautz_connectivity (hd : 2 ≤ d) (hn : 1 ≤ n) :
    (kautz d n hd hn).graph.vertexConnectivity = d ∧ (kautz d n hd hn).graph.edgeConnectivity = d := by
  have a := (kautzBase d hd).iterate_connectivity (n-1)
  have t : (kautzBase d hd).graph.vertexConnectivity = d :=
    ((completeDigraph d).complete_connectivity (complete_digraph d)).1.trans (by simp [DGraph.order])
  rw [t] at a
  let X := kautz d n hd hn
  change d ≤ X.graph.vertexConnectivity at a
  have s := X.graph.vertex_edge
  obtain ⟨x⟩ := X.graph.vertices
  have e : X.graph.edgeConnectivity ≤ d := X.graph.edge_minDegree.trans
    (((X.graph.min_lesser x).trans (min_le_left _ _)).trans ((kautz_parameters hd hn).2.1 x).1.le)
  change X.graph.vertexConnectivity = _ ∧ X.graph.edgeConnectivity = _
  omega

theorem deBruijn_connectivity (hd : 2 ≤ d) (hn : 1 ≤ n) :
    (deBruijn d n hd hn).graph.vertexConnectivity = d-1 ∧
    (deBruijn d n hd hn).graph.edgeConnectivity = d-1 := by
  let X := deBruijn d n hd hn
  have base : (floweredBase d hd).graph.vertexConnectivity = d-1 := by
    rw [(floweredBase d hd).graph.vertex_complete (fun x y _ => ⟨(x,y),rfl⟩)]
    exact congrArg (· - 1) (Fintype.card_fin _)
  have a := (floweredBase d hd).iterate_connectivity (n-1)
  rw [base] at a
  change d-1 ≤ X.graph.vertexConnectivity at a
  have s := X.graph.vertex_edge
  obtain ⟨e,l⟩ := card_pos.mp (show 0 < X.graph.loops.card from
    (deBruijn_loops hd hn).1.symm ▸ (show 0 < d by omega))
  have t := X.graph.loop_upper (a := e) (mem_filter.mp l).2
  have r : X.graph.outDegree (X.graph.tail e) = d := ((deBruijn_parameters hd hn).2.1 _).1
  rw [r] at t
  change X.graph.vertexConnectivity = _ ∧ X.graph.edgeConnectivity = _
  omega

end Xu
