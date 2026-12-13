import XuGraph.Chapter07.CayleySubgroups
import XuGraph.Chapter07.AtomBounds
import XuGraph.Chapter07.CayleyCyclic

namespace Xu
open Finset
open scoped Classical
noncomputable section

namespace Cayley

variable {Γ : Type*} [CommGroup Γ] {S A B : Finset Γ}

theorem abelian_reverse (S : Finset Γ) (x y : Γ) :
    (digraph S).Arc (y⁻¹) (x⁻¹) ↔ (digraph S).Arc x y := by
  rw [arc,arc,inv_inv,mul_comm]

variable [Fintype Γ]

theorem invert_sides (a : (digraph S).KSides A B) :
    (digraph S).KSides (invSet B) (invSet A) := by
  refine ⟨⟨a.right.map,a.left.map,(disjoint_map _).mpr a.disjoint.symm,?_⟩,a.strong,?_⟩
  · intro x i y j h
    exact a.missing _ (mem_invSet.mp j) _ (mem_invSet.mp i) ((abelian_reverse S x y).mpr h)
  rw [invSet,invSet,card_map,card_map,add_comm B.card]
  exact a.size

theorem signs_at_one (a : (digraph S).KAtom A) (i : 1 ∈ A) :
    (digraph S).PositiveAtom A ∧ (digraph S).NegativeAtom A := by
  have h : invSet A = A := by
    ext x
    rw [mem_invSet]
    exact (subgroup a i).inv_mem_iff
  rcases DGraph.atom_sign.mp a with b|b
  · have t := invert_sides b.1.choose_spec
    rw [h] at t
    exact ⟨b,⟨⟨_,t⟩,b.2⟩⟩
  have t := invert_sides b.1.choose_spec
  rw [h] at t
  exact ⟨⟨⟨_,t⟩,b.2⟩,b⟩

theorem abelian_signs (a : (digraph S).KAtom A) :
    (digraph S).PositiveAtom A ∧ (digraph S).NegativeAtom A := by
  obtain ⟨x,i⟩ := a.1.nonempty
  let p := byLeft S x⁻¹
  have w : (digraph S).KAtom (A.map p.val.toEmbedding) :=
    DGraph.atom_sign.mpr ((DGraph.atom_sign.mp a).imp (fun t => t.move p) (fun t => t.move p))
  obtain ⟨f,h⟩ := signs_at_one w (mem_map.mpr ⟨x,i,inv_mul_cancel _⟩)
  have e : (A.map p.val.toEmbedding).map p.val.symm.toEmbedding = A := by
    rw [map_map,show p.val.toEmbedding.trans p.val.symm.toEmbedding =
      Function.Embedding.refl Γ by ext x; exact p.val.symm_apply_apply x,Finset.map_refl]
  rw [← e]
  exact ⟨f.move p⁻¹,h.move p⁻¹⟩

theorem abelian_atoms :
    (∃ A, (digraph S).PositiveAtom A ∧ (digraph S).NegativeAtom A) ↔
    Generates S ∧ ∃ x y, x ≠ y ∧ ¬(digraph S).Arc x y := by
  constructor
  · rintro ⟨A,b,_⟩
    have a : (digraph S).KAtom A := DGraph.atom_sign.mpr (.inl b)
    refine ⟨(strong_iff S).mp a.strong,?_⟩
    by_contra q
    push Not at q
    exact DGraph.no_atom_complete q a
  rintro ⟨g,p⟩
  obtain ⟨A,a⟩ := DGraph.has_atom ((strong_iff S).mpr g) p
  exact ⟨A,abelian_signs a⟩

theorem two_no_atom (A : Finset (Multiplicative (Fin 2))) :
    ¬(digraph (addSteps ({1} : Finset (Fin 2)))).KAtom A :=
  DGraph.no_atom_complete unit_pair.2

end Cayley

end
end Xu
