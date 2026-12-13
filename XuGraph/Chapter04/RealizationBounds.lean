import XuGraph.Chapter04.ConnectivityExamples
import XuGraph.Chapter04.GreedyPairs
import XuGraph.Chapter01.LineObstructions

namespace Xu
open Finset
open scoped Classical

namespace UGraph
variable {V E : Type*} (G : UGraph V E) [Fintype V] [Fintype E]

theorem simultaneous_zero : G.vertexConnectivity = 0 ↔ G.edgeConnectivity = 0 := by
  constructor
  · intro z
    cases subsingleton_or_nontrivial V with
    | inl t => rw [← G.symmetric_edge,G.symmetric.edge_subsingleton]
    | inr t =>
      by_contra! a
      have u : 1 ≤ G.vertexConnectivity := G.one_connected.mpr (G.one_edge.mp (Nat.one_le_iff_ne_zero.mpr a))
      omega
  intro h
  have := G.symmetric.vertex_edge
  rw [G.symmetric_vertex,G.symmetric_edge] at this
  omega

variable [DecidableEq V]

theorem simple_min_le (s : G.Simple) : G.minDegree ≤ G.order - 1 := by
  rw [← G.symmetric_min]
  exact G.symmetric.simple_min_le (G.symmetric_simple s)

theorem min_vertex_lower (s : G.Simple) :
    min G.minDegree (2 * G.minDegree + 2 - G.order) ≤ G.vertexConnectivity := by
  by_cases t : 2 * G.minDegree + 2 ≤ G.order
  · omega
  have := G.simple_min_le s
  exact G.vertex_by_min s (by omega) (by omega)

omit [Fintype V] in
theorem clique_cut {A : Finset V} (all : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y)
    (S : Set V) {x y : V} (a : x ∈ A) (b : y ∈ A) (i : x ∈ S) (j : y ∉ S) :
    A.card - 1 ≤ (G.cutFin S).card := by
  let D := G.symmetric
  let f : E × Bool → V := fun e => if D.tail e = x then D.head e else D.tail e
  rw [← card_erase_of_mem a,← G.symmetric_cut,DGraph.outSize,← card_filter]
  refine (card_le_card (t := (univ.filter (D.Leaves S)).image f) ?_).trans card_image_le
  intro z m
  obtain ⟨d,zA⟩ := mem_erase.mp m
  by_cases p : z ∈ S
  · obtain ⟨e,w⟩ := G.paired_arc.mpr (all z zA y b (by rintro rfl;exact j p))
    change D.ends e = (z,y) at w
    exact mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,by simp [DGraph.Leaves,DGraph.tail,DGraph.head,w,p,j]⟩,
      by simp [f,DGraph.tail,w,d]⟩
  obtain ⟨e,w⟩ := G.paired_arc.mpr (all x a z zA d.symm)
  change D.ends e = (x,z) at w
  exact mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,by simp [DGraph.Leaves,DGraph.tail,DGraph.head,w,i,p]⟩,
    by simp [f,DGraph.tail,DGraph.head,w]⟩

end UGraph

namespace Parameters

inductive Realized : ℕ → ℕ → ℕ → ℕ → Prop
  | of_graph {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (G : UGraph V E)
      (s : G.Simple) : Realized G.order G.minDegree G.vertexConnectivity G.edgeConnectivity

def Possible (n d k l : ℕ) := d < n ∧ k ≤ l ∧ l ≤ d ∧ (k = 0 → l = 0) ∧
  (n / 2 ≤ d → l = d) ∧ min d (2*d+2-n) ≤ k

def Printed (n d k l : ℕ) := (k ≤ l ∧ l ≤ d ∧ d ≤ n/2) ∨
  (1 ≤ 2*d+2-n ∧ 2*d+2-n ≤ k ∧ k ≤ l ∧ l ≤ d ∧ d < n-1) ∨
  (k = l ∧ l = d ∧ d = n-1)

variable {n d k l : ℕ}

theorem necessary (h : Realized n d k l) : Possible n d k l := by
  cases h with
  | of_graph G s =>
    haveI := G.vertices
    have t : 0 < G.order := Fintype.card_pos
    have b := G.simple_min_le s
    exact ⟨by omega,G.whitney_bounds.1,G.whitney_bounds.2,G.simultaneous_zero.mp,G.edge_half_order s,
      G.min_vertex_lower s⟩

theorem printed_counter :
    Printed 4 1 0 1 ∧ ¬Realized 4 1 0 1 ∧
    Printed 4 2 1 1 ∧ ¬Realized 4 2 1 1 ∧
    Printed 7 3 1 1 ∧ ¬Realized 7 3 1 1 := by
  refine ⟨by unfold Printed;omega,fun h => ?_,by unfold Printed;omega,fun h => ?_,
    by unfold Printed;omega,fun h => ?_⟩ <;> have t := necessary h <;> unfold Possible at t <;> omega

theorem of_values {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (G : UGraph V E) (s : G.Simple) (a : G.order = n) (b : G.minDegree = d)
    (c : G.vertexConnectivity = k) (t : G.edgeConnectivity = l) : Realized n d k l := by
  subst n d k l
  exact Realized.of_graph G s

theorem complete (d : ℕ) : Realized (d+1) d d d := by
  let G := UGraph.asGraph (⊤ : SimpleGraph (Fin (d+1)))
  have c : G.Complete := ⟨UGraph.asGraph_simple _,fun x y i => (UGraph.asGraph_adj _ _ _).mpr i⟩
  have a : G.order = d+1 := Fintype.card_fin _
  obtain ⟨u,v⟩ := G.complete_connectivity c
  have t := G.whitney_bounds.2
  have b := G.simple_min_le c.1
  exact of_values G c.1 a (by omega) (by omega) (by omega)

end Parameters
end Xu
