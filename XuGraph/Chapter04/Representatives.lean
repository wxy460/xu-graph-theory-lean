import XuGraph.Chapter04.VertexMenger

namespace Xu.Representatives
open Finset
open scoped Classical
variable {X : Type*} {m : ℕ} {A B : Fin m → Set X}

def Transversal (A : Fin m → Set X) (T : Set X) :=
  ∃ f : Fin m → X, Function.Injective f ∧ (∀ i, f i ∈ A i) ∧ Set.range f = T

def overlap (A B : Fin m → Set X) (I J : Finset (Fin m)) :=
  (⋃ i ∈ I, A i) ∩ (⋃ j ∈ J, B j)

def Condition (A B : Fin m → Set X) :=
  ∀ I J : Finset (Fin m), ((I.card + J.card - m : ℕ) : ℕ∞) ≤ (overlap A B I J).encard

theorem necessary {T : Set X} (u : Transversal A T) (w : Transversal B T) :
    Condition A B := by
  obtain ⟨f,a,b,i⟩ := u
  obtain ⟨g,c,d,j⟩ := w
  intro I J
  let s := I.image f
  let t := J.image g
  have contain : s ∪ t ⊆ univ.image f := by
    intro x h
    rcases mem_union.mp h with l|r
    · obtain ⟨v,_,rfl⟩ := mem_image.mp l
      exact mem_image.mpr ⟨_,mem_univ _,rfl⟩
    obtain ⟨v,_,rfl⟩ := mem_image.mp r
    have y : g v ∈ Set.range f := by rw [i,← j]; exact ⟨v,rfl⟩
    obtain ⟨p,z⟩ := y
    exact mem_image.mpr ⟨p,mem_univ _,z⟩
  have inside : (↑(s ∩ t) : Set X) ⊆ overlap A B I J := by
    intro x h
    obtain ⟨l,r⟩ := mem_inter.mp h
    obtain ⟨v,y,rfl⟩ := mem_image.mp l
    obtain ⟨p,z,e⟩ := mem_image.mp r
    exact ⟨Set.mem_iUnion₂.mpr ⟨v,y,b v⟩,Set.mem_iUnion₂.mpr ⟨p,z,e ▸ d p⟩⟩
  have h := card_union_add_card_inter s t
  have q := card_le_card contain
  have w : s.card = I.card := card_image_of_injective _ a
  have z : t.card = J.card := card_image_of_injective _ c
  rw [card_image_of_injective _ a,card_univ,Fintype.card_fin] at q
  exact le_trans (by rw [Set.encard_coe_eq_coe_finsetCard]
                     exact Nat.cast_le.mpr (by omega)) (Set.encard_le_encard inside)

theorem restrict_finite (h : Condition A B) :
    ∃ T : Finset X, ∀ I J : Finset (Fin m), ∃ U : Finset X,
      U ⊆ T ∧ (↑U : Set X) ⊆ overlap A B I J ∧ I.card + J.card ≤ m + U.card := by
  have t (I J : Finset (Fin m)) : ∃ U : Finset X,
      (↑U : Set X) ⊆ overlap A B I J ∧ I.card + J.card ≤ m + U.card := by
    obtain ⟨W,i,j⟩ := Set.exists_subset_encard_eq (h I J)
    have a : W.Finite := Set.encard_lt_top_iff.mp (by rw [j];exact ENat.coe_lt_top _)
    rw [a.encard_eq_coe_toFinset_card] at j
    have e := Nat.cast_injective (R := ℕ∞) j
    exact ⟨a.toFinset,by simpa using i,by omega⟩
  choose W r w using t
  refine ⟨univ.biUnion (fun i => univ.biUnion (W i)),fun I J => ⟨W I J,?_,r I J,w I J⟩⟩
  exact fun v l => mem_biUnion.mpr ⟨I,mem_univ _,mem_biUnion.mpr ⟨J,mem_univ _,l⟩⟩

inductive Node (m : ℕ) (T : Finset X) where
  | start | left (i : Fin m) | middle (v : ↥T) | right (i : Fin m) | stop

open Node
variable {T : Finset X}

noncomputable instance finiteNodes : Fintype (Node m T) := by
  let f : Bool ⊕ Fin m ⊕ ↥T ⊕ Fin m → Node m T :=
    Sum.elim (fun b => if b then start else stop) (Sum.elim left (Sum.elim middle right))
  apply Fintype.ofSurjective f
  rintro (_|i|v|j|_)
  · exact ⟨.inl true,rfl⟩
  · exact ⟨.inr (.inl i),rfl⟩
  · exact ⟨.inr (.inr (.inl v)),rfl⟩
  · exact ⟨.inr (.inr (.inr j)),rfl⟩
  exact ⟨.inl false,rfl⟩

def link (A B : Fin m → Set X) (T : Finset X) : Node m T → Node m T → Prop
  | .start,.left _ => True
  | .left i,.middle v => v.val ∈ A i
  | .middle v,.right j => v.val ∈ B j
  | .right _,.stop => True
  | _,_ => False

abbrev Arcs (A B : Fin m → Set X) (T : Finset X) :=
  {e : Node m T × Node m T // link A B T e.1 e.2}

def network (A B : Fin m → Set X) (T : Finset X) : DGraph (Node m T) (Arcs A B T) :=
  ⟨⟨start⟩,Subtype.val⟩

theorem no_shortcut : ¬ (network A B T).Arc start stop := by
  rintro ⟨⟨⟨x,y⟩,w⟩,e⟩
  change (x,y) = (start,stop) at e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  exact w

theorem triple {i j : Fin m} {v : ↥T} (a : v.val ∈ A i) (b : v.val ∈ B j)
    {S : Finset (Node m T)} (p : Chain.Separator (network A B T).step start stop S) :
    left i ∈ S ∨ middle v ∈ S ∨ right j ∈ S := by
  let w : (network A B T).DirectedWalk start stop :=
    .cons ⟨(start,left i),trivial⟩ (y := left i) rfl
    (.cons ⟨(left i,middle v),a⟩ (y := middle v) rfl
    (.cons ⟨(middle v,right j),b⟩ (y := right j) rfl
    (.cons ⟨(right j,stop),trivial⟩ rfl (.nil stop))))
  obtain ⟨z,t,r⟩ := p.2.2 w
  simp [w,Chain.vertices] at t
  rcases t with rfl|rfl|rfl|rfl|rfl
  · exact (p.1 r).elim
  · exact .inl r
  · exact .inr (.inl r)
  · exact .inr (.inr r)
  exact (p.2.1 r).elim

end Xu.Representatives
