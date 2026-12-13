import XuGraph.Chapter07.PointOrbits

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

structure OrbitPartition (R : V → V → Prop) (P : Finset V → Prop) (m : ℕ) : Prop where
  exists_part : ∃ A, P A
  transitive : PointTransitive R
  nonempty : ∀ {A}, P A → A.Nonempty
  outside : ∀ {A}, P A → ∃ y, y ∉ A
  size : ∀ {A}, P A → A.card = m
  move : ∀ {A}, P A → ∀ p : relGroup R, P (A.map p.val.toEmbedding)
  disjoint : ∀ {A B}, P A → P B → A ≠ B → Disjoint A B

namespace OrbitPartition
variable {R : V → V → Prop} {P : Finset V → Prop} {A B C : Finset V}

theorem unique (b : OrbitPartition R P m) (a : P A) (c : P B) (i : x ∈ A) (j : x ∈ B) :
    A = B := by
  by_contra d
  exact disjoint_left.mp (b.disjoint a c d) i j

theorem into (b : OrbitPartition R P m) (a : P A) (c : P B)
    (i : x ∈ A) (j : y ∈ B) : ∃ p : relGroup R, p.val x = y ∧ A.map p.val.toEmbedding = B := by
  obtain ⟨p,rfl⟩ := b.transitive x y
  exact ⟨p,rfl,b.unique (b.move a p) c (mem_map_of_mem _ i) j⟩

theorem incidence (b : OrbitPartition R P m) (x : V) : ∃! A, P A ∧ x ∈ A := by
  obtain ⟨A,a⟩ := b.exists_part
  obtain ⟨y,j⟩ := b.nonempty a
  obtain ⟨p,rfl⟩ := b.transitive y x
  exact ⟨_,⟨b.move a p,mem_map_of_mem _ j⟩,fun _ c =>
    b.unique c.1 (b.move a p) c.2 (mem_map_of_mem _ j)⟩

theorem similar (b : OrbitPartition R P m) (a : P A) (c : P C) :
    ∃ p : relGroup R, A.map p.val.toEmbedding = C := by
  obtain ⟨x,i⟩ := b.nonempty a
  obtain ⟨y,j⟩ := b.nonempty c
  obtain ⟨p,_,h⟩ := b.into a c i j
  exact ⟨p,h⟩

theorem induced (b : OrbitPartition R P m) (a : P A) :
    PointTransitive (inducedRel R A) := by
  intro x y
  obtain ⟨p,e,v⟩ := b.into a a x.property y.property
  have h (z : V) : p.val z ∈ A ↔ z ∈ A := by
    nth_rw 1 [← v]
    exact mem_map' p.val.toEmbedding
  exact ⟨⟨p.val.subtypePerm h,fun u w => p.property u w⟩,Subtype.ext e⟩

variable [Fintype V]

def parts (P : Finset V → Prop) [Fintype V] : Finset (Finset V) := univ.filter P

theorem mem_parts : A ∈ parts P ↔ P A := by simp only [parts,mem_filter,mem_univ,true_and]

theorem covers (b : OrbitPartition R P m) : (parts P).biUnion id = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨A,⟨a,i⟩,_⟩ := b.incidence x
  exact mem_biUnion.mpr ⟨A,mem_parts.mpr a,i⟩

theorem pairwise (b : OrbitPartition R P m) : (parts P : Set (Finset V)).PairwiseDisjoint id :=
  fun _ i _ j => b.disjoint (mem_parts.mp i) (mem_parts.mp j)

theorem order (b : OrbitPartition R P m) : Fintype.card V = (parts P).card * m := by
  rw [← card_univ,← b.covers,card_biUnion b.pairwise]
  exact (sum_congr rfl (g := fun _ => m) fun _ h => b.size (mem_parts.mp h)).trans
    (by rw [sum_const,smul_eq_mul])

theorem many (b : OrbitPartition R P m) : 1 < (parts P).card := by
  obtain ⟨A,a⟩ := b.exists_part
  obtain ⟨y,j⟩ := b.outside a
  obtain ⟨B,⟨c,i⟩,_⟩ := b.incidence y
  exact one_lt_card.mpr ⟨A,mem_parts.mpr a,B,mem_parts.mpr c,fun e => j (e.symm ▸ i)⟩

theorem prime (b : OrbitPartition R P m) (p : Nat.Prime (Fintype.card V)) : m = 1 := by
  rw [b.order] at p
  exact (Nat.prime_mul_iff.mp p).elim (fun h => h.2) (fun h => ((ne_of_gt b.many) h.2).elim)

end OrbitPartition

end
end Xu
