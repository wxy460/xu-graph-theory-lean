import XuGraph.Chapter03.Subdivisions
import XuGraph.Chapter03.LiftClusters

namespace Xu.UGraph
open Finset
open scoped Classical
universe u
variable {V E : Type*} {A B C D : Type u} {K : UGraph A B} {H : UGraph C D} {G : UGraph V E}

theorem Subdivision.pairs [Finite A] (s : K.Subdivision H) :
    Finite C ∧ ∃ (f : A ↪ C) (P : Finset (A × A)),
      #P + 2 * Nat.card A ≤ 2 * Nat.card C ∧
      ∀ x y, K.Adj x y → ¬ H.Adj (f x) (f y) → (x,y) ∈ P := by
  haveI := K.vertices
  induction s with
  | refl => exact ⟨inferInstance,Function.Embedding.refl _,∅,by simp,fun _ _ a n => (n a).elim⟩
  | @iso _ _ _ _ _ _ _ a ih =>
    obtain ⟨f₀,f,P,b,p⟩ := ih
    obtain ⟨e⟩ := a
    exact ⟨Finite.of_equiv _ e.vertex,f.trans e.vertex.toEmbedding,P,by rw [← Nat.card_congr e.vertex];exact b,
      fun x y h n => p x y h fun m => n ((e.adj _ _).mp m)⟩
  | @split W F L _ S small ih =>
    obtain ⟨f₀,f,P,b,p⟩ := ih
    letI := small.fintype
    let r (e : S) := (Function.invFun f (L.startAt e.val), Function.invFun f (L.finishAt e.val))
    let J := (univ.image r) ∪ (univ.image (Prod.swap ∘ r))
    refine ⟨inferInstance,f.trans Function.Embedding.inl,P ∪ J,?_,?_⟩
    · have j := card_union_le (univ.image r) (univ.image (Prod.swap ∘ r))
      have i : #J ≤ #(univ : Finset S) + #(univ : Finset S) :=
        j.trans (Nat.add_le_add card_image_le card_image_le)
      rw [card_univ,← Nat.card_eq_fintype_card] at i
      rw [Nat.card_sum]
      have := card_union_le P J
      omega
    intro x y h n
    by_cases a : L.Adj (f x) (f y)
    · obtain ⟨e,q⟩ := a
      apply mem_union_right
      have t : e ∈ S := by
        by_contra o
        apply n
        refine ⟨.inl ⟨e,o⟩,?_⟩
        exact congrArg (Sym2.map (@Sum.inl W ↥S)) ((L.at_pair e).trans q)
      let z : S := ⟨e,t⟩
      have d := Function.leftInverse_invFun f.injective
      rcases Sym2.eq_iff.mp ((L.at_pair e).trans q) with ⟨i,j⟩|⟨i,j⟩
      · exact mem_union_left _ (mem_image.mpr ⟨z,mem_univ _,by simp [r,z,i,j,d _]⟩)
      exact mem_union_right _ (mem_image.mpr ⟨z,mem_univ _,by simp [r,z,i,j,d _]⟩)
    exact mem_union_left _ (p x y h a)

theorem ContainsSubdivision.missing_pairs [Finite A] [Finite V]
    (h : G.ContainsSubdivision K) :
    ∃ (f : A ↪ V) (P : Finset (A × A)), #P + 2 * Nat.card A ≤ 2 * Nat.card V ∧
      ∀ x y, K.Adj x y → ¬ G.Adj (f x) (f y) → (x,y) ∈ P := by
  obtain ⟨C,D,H,s,i,_,t⟩ := h
  obtain ⟨_,f,P,b,p⟩ := s.pairs
  exact ⟨f.trans i,P,b.trans (Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective _ i.injective)),
    fun x y a n => p x y a fun q => n (t.adj q)⟩

end Xu.UGraph
