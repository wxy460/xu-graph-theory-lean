import XuGraph.Chapter07.VertexLambda

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace DGraph
variable {D : DGraph V E} {A B C F₀ T S U : Finset V} [Fintype V]

def outBlock (D : DGraph V E) (A : Finset V) (x : V) := #(A.filter (D.Arc x))

def inBlock (D : DGraph V E) (A : Finset V) (y : V) := #(A.filter fun x => D.Arc x y)

omit [Fintype V] in
theorem block_sum (D : DGraph V E) (A B : Finset V) :
    ∑ x ∈ A, D.outBlock B x = ∑ y ∈ B, D.inBlock A y := by
  simp only [outBlock,inBlock,card_filter]
  rw [sum_comm]

omit [Fintype V] in
theorem outBlock_move (D : DGraph V E) (p : D.pointGroup) (x : V) (A : Finset V) :
    D.outBlock (A.map p.val.toEmbedding) (p.val x) = D.outBlock A x := by
  unfold outBlock
  rw [filter_map]
  have h (y : V) : D.Arc (p.val x) (p.val.toEmbedding y) ↔ D.Arc x y := (p.property _ _).symm
  rw [card_map]
  exact congrArg Finset.card (filter_congr fun y _ => h y)

omit [Fintype V] in
theorem inBlock_move (D : DGraph V E) (p : D.pointGroup) (x : V) (A : Finset V) :
    D.inBlock (A.map p.val.toEmbedding) (p.val x) = D.inBlock A x := by
  unfold inBlock
  rw [filter_map]
  have h (y : V) : D.Arc (p.val.toEmbedding y) (p.val x) ↔ D.Arc y x := (p.property _ _).symm
  rw [card_map]
  exact congrArg Finset.card (filter_congr fun y _ => h y)

variable {P : Finset V → Prop}

omit [Fintype V] in
theorem part_regular (b : OrbitPartition D.Arc P m) (a : P A) (i : x ∈ A) :
    ∀ B, P B → ∀ y ∈ B, D.outBlock B y = D.outBlock A x ∧ D.inBlock B y = D.outBlock A x := by
  have v (B) (c : P B) (y) (j : y ∈ B) :
      D.outBlock B y = D.outBlock A x ∧ D.inBlock B y = D.inBlock A x := by
    obtain ⟨p,rfl,rfl⟩ := b.into a c i j
    exact ⟨D.outBlock_move p x A,D.inBlock_move p x A⟩
  have q := D.block_sum A A
  rw [sum_congr rfl (fun y j => (v A a y j).1),sum_congr rfl (fun y j => (v A a y j).2),
    sum_const,sum_const,smul_eq_mul,smul_eq_mul] at q
  exact fun B c y j => ⟨(v B c y j).1,(v B c y j).2.trans
    (Nat.eq_of_mul_eq_mul_left (card_pos.mpr (b.nonempty a)) q.symm)⟩

theorem outBlock_fringe (D : DGraph V E) (i : x ∈ A) :
    D.outBlock A x + D.outBlock (D.fringe A) x = countRow D.Arc x := by
  unfold outBlock countRow
  rw [← card_union_of_disjoint ((D.fringe_disjoint A).mono
    (filter_subset _ _) (filter_subset _ _)),← filter_union]
  apply congrArg Finset.card
  ext y
  simp only [mem_filter,mem_univ,true_and]
  exact and_iff_right_of_imp fun e => mem_union.mpr (if j : y ∈ A then .inl j else
    .inr (mem_fringe.mpr ⟨j,_,i,e⟩))

theorem inBlock_disjoint (D : DGraph V E) (d : Disjoint A B) (y : V) :
    D.inBlock A y + D.inBlock B y ≤ countRow (fun u v => D.Arc v u) y := by
  unfold inBlock countRow
  rw [← card_union_of_disjoint (d.mono (filter_subset _ _) (filter_subset _ _)),← filter_union]
  exact card_le_card (filter_subset_filter _ (subset_univ _))

omit [Fintype V] in
theorem blocks_asym (s : D.Simple) (o : ∀ x y, D.Arc x y → ¬D.Arc y x) (i : x ∈ A) :
    D.outBlock A x + D.inBlock A x < A.card := by
  have d : Disjoint (A.filter (D.Arc x)) (A.filter fun y => D.Arc y x) :=
    disjoint_left.mpr fun _ a b => o _ _ (mem_filter.mp a).2 (mem_filter.mp b).2
  rw [outBlock,inBlock,← card_union_of_disjoint d]
  apply card_lt_card
  refine ⟨union_subset (filter_subset _ _) (filter_subset _ _),fun h => ?_⟩
  rcases mem_union.mp (h i) with f|f <;> exact D.arc_distinct s (mem_filter.mp f).2 rfl

end DGraph

end
end Xu
