import XuGraph.Chapter04.ShortDiameter

namespace Xu
open Finset
open scoped Classical
variable {V E : Type*} {k : ℕ} {A B : Finset V}

namespace Chain
variable {R : E → V → V → Prop}

structure Gap (R : E → V → V → Prop) (A B : Finset V) : Prop where
  left : A.Nonempty
  right : B.Nonempty
  disjoint : Disjoint A B
  missing : ∀ x ∈ A, ∀ y ∈ B, ¬ ∃ e, R e x y

variable [Fintype V]

theorem Gap.bound (g : Gap R A B) : A.card + B.card + connectivity R ≤ Fintype.card V := by
  obtain ⟨x,i⟩ := g.left
  obtain ⟨y,j⟩ := g.right
  let S := (A ∪ B)ᶜ
  have a : x ∉ S := by simp [S,i]
  have b : y ∉ S := by simp [S,j]
  have c : Disconnects R S := by
    refine ⟨x,y,(separator_iff a b).mpr fun r => ?_⟩
    suffices ∀ z, Avoiding R S x z → z ∈ A from disjoint_left.mp g.disjoint (this y r) j
    intro z t
    induction t with
    | refl => exact i
    | @tail u v _ l ih =>
      have h := l.2.1
      simp only [S,mem_compl,not_not,mem_union] at h
      exact h.resolve_right (fun m => g.missing _ ih _ m l.2.2)
  have v := c.bound
  unfold S at v
  rw [card_compl,card_union_of_disjoint g.disjoint] at v
  have w := card_le_univ (A ∪ B)
  rw [card_union_of_disjoint g.disjoint] at w
  omega

theorem Disconnects.gap {S : Finset V} (g : Disconnects R S) :
    ∃ A B, Gap R A B ∧ A.card + B.card + S.card = Fintype.card V := by
  obtain ⟨x,i,y,j,r⟩ := disconnects_iff.mp g
  let A := Sᶜ.filter (Avoiding R S x)
  let B := Sᶜ \ A
  have d : Disjoint A B := disjoint_left.mpr fun _ u v => (mem_sdiff.mp v).2 u
  refine ⟨A,B,⟨⟨x,mem_filter.mpr ⟨mem_compl.mpr i,.refl⟩⟩,
    ⟨y,mem_sdiff.mpr ⟨mem_compl.mpr j,fun t => r (mem_filter.mp t).2⟩⟩,d,?_⟩,?_⟩
  · intro a t b u p
    obtain ⟨m,n⟩ := mem_filter.mp t
    obtain ⟨w,z⟩ := mem_sdiff.mp u
    exact z (mem_filter.mpr ⟨w,n.tail ⟨mem_compl.mp m,mem_compl.mp w,p⟩⟩)
  rw [← card_union_of_disjoint d,union_sdiff_of_subset (show A ⊆ Sᶜ from filter_subset _ _),
    card_compl,Nat.sub_add_cancel (card_le_univ S)]

theorem gap_criterion (b : k ≤ Fintype.card V - 1) :
    k ≤ connectivity R ↔ ∀ A B, Gap R A B → A.card + B.card + k ≤ Fintype.card V := by
  refine ⟨fun h _ _ m => (Nat.add_le_add_left h _).trans m.bound,fun h => ?_⟩
  refine connectivity_iff.mpr ⟨b,fun S m => ?_⟩
  obtain ⟨A,B,g,u⟩ := m.gap
  have := h _ _ g
  omega

end Chain

namespace DGraph
variable (D : DGraph V E) [Fintype V] [Fintype E] [DecidableEq V]

def lesser (x : V) := min (D.outDegree x) (D.inDegree x)

theorem min_lesser (x : V) : D.minDegree ≤ D.lesser x :=
  min_le_min (inf'_le D.outDegree (mem_univ x)) (inf'_le D.inDegree (mem_univ x))

theorem out_bound_by_nonneighbors (s : D.Simple) {x : V} (i : x ∉ B)
    (m : ∀ y ∈ B, ¬D.Arc x y) : D.outDegree x + B.card + 1 ≤ D.order := by
  let N := univ.filter (D.Arc x)
  have d : Disjoint N B := disjoint_left.mpr fun y n j => m y j (mem_filter.mp n).2
  have b : x ∉ N ∪ B := by
    simp [N,i,show ¬ D.Arc x x from fun p => D.arc_distinct s p rfl]
  have c := card_le_univ (insert x (N ∪ B))
  rw [card_insert_of_notMem b,card_union_of_disjoint d] at c
  rw [D.out_card s]
  exact c

theorem side_bounds (s : D.Simple) (g : Chain.Gap D.step A B) :
    (∀ x ∈ A, D.lesser x + B.card + 1 ≤ D.order) ∧
    (∀ y ∈ B, D.lesser y + A.card + 1 ≤ D.order) := by
  constructor
  · intro x i
    exact (Nat.add_le_add_right (Nat.add_le_add_right (min_le_left _ _) _) _).trans
      (D.out_bound_by_nonneighbors s (fun j => disjoint_left.mp g.disjoint i j) (g.missing x i))
  intro y j
  have t := D.reverse.out_bound_by_nonneighbors (D.reverse_simple s) (B := A)
    (x := y) (fun i => disjoint_left.mp g.disjoint i j) (fun x i p => g.missing x i y j (D.reverse_arc.mp p))
  exact (Nat.add_le_add_right (Nat.add_le_add_right (min_le_right _ _) _) _).trans t

theorem vertex_by_min (s : D.Simple) (b : k ≤ D.order - 1)
    (h : D.order + k ≤ 2 * D.minDegree + 2) : D.KConnected k := by
  apply (Chain.gap_criterion b).mpr
  intro A B g
  obtain ⟨x,i⟩ := g.left
  obtain ⟨y,j⟩ := g.right
  have p := (D.side_bounds s g).1 x i
  have q := (D.side_bounds s g).2 y j
  have r := D.min_lesser x
  have t := D.min_lesser y
  change _ ≤ D.order
  omega

theorem simple_min_le (s : D.Simple) : D.minDegree ≤ D.order - 1 := by
  obtain ⟨x⟩ := D.vertices
  have a := D.out_bound_by_nonneighbors s (x := x) (B := ∅) (notMem_empty _) (by simp)
  have b : D.minDegree ≤ D.outDegree x := (D.min_lesser _).trans (min_le_left _ _)
  omega

theorem dense_vertex (s : D.Simple) (p : D.order - 2 ≤ D.minDegree) :
    D.vertexConnectivity = D.minDegree :=
  le_antisymm (D.vertex_edge.trans D.edge_minDegree) (D.vertex_by_min s (D.simple_min_le s) (by omega))

end DGraph

namespace UGraph
variable (G : UGraph V E) [Fintype V] [Fintype E] [DecidableEq V]

theorem vertex_by_min (s : G.Simple) (b : k ≤ G.order - 1)
    (h : G.order + k ≤ 2 * G.minDegree + 2) : G.KConnected k := by
  rw [KConnected,← G.symmetric_vertex]
  exact G.symmetric.vertex_by_min (G.symmetric_simple s) b (by rw [G.symmetric_min];exact h)

theorem dense_vertex (s : G.Simple) (p : G.order - 2 ≤ G.minDegree) :
    G.vertexConnectivity = G.minDegree := by
  rw [← G.symmetric_vertex,← G.symmetric_min]
  apply G.symmetric.dense_vertex (G.symmetric_simple s)
  rw [G.symmetric_min]
  exact p

end UGraph
end Xu
