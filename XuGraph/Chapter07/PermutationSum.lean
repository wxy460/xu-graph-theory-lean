import XuGraph.Chapter07.PointGroup

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

def permPair (A : Subgroup (Equiv.Perm V)) (B : Subgroup (Equiv.Perm W)) :
    A × B →* Equiv.Perm (V ⊕ W) :=
  (Equiv.Perm.sumCongrHom V W).comp (A.subtype.prodMap B.subtype)

def permSum (A : Subgroup (Equiv.Perm V)) (B : Subgroup (Equiv.Perm W)) :=
  (permPair A B).range

variable {A : Subgroup (Equiv.Perm V)} {B : Subgroup (Equiv.Perm W)}

theorem permPair_left (g : A × B) (x : V) :
    permPair A B g (.inl x) = .inl (g.1.val x) := rfl

theorem permPair_right (g : A × B) (y : W) :
    permPair A B g (.inr y) = .inr (g.2.val y) := rfl

def permSumIso (A : Subgroup (Equiv.Perm V)) (B : Subgroup (Equiv.Perm W)) :
    A × B ≃* permSum A B :=
  MulEquiv.ofBijective (permPair A B).rangeRestrict <| by
    refine ⟨?_,(permPair A B).rangeRestrict_surjective⟩
    intro g h eq
    have t : permPair A B g = permPair A B h := congrArg Subtype.val eq
    apply Prod.ext
    · exact Subtype.ext (Equiv.ext fun x => Sum.inl.inj (DFunLike.congr_fun t (.inl x)))
    exact Subtype.ext (Equiv.ext fun y => Sum.inr.inj (DFunLike.congr_fun t (.inr y)))

theorem on_summand {Z : Type*} (p : Equiv.Perm Z) (i : V → Z) (j : W → Z)
    (hi : Function.Injective i) (hj : Function.Injective j)
    (f : ∀ x, ∃ y, p (i x) = j y) (g : ∀ y, ∃ x, p (i x) = j y) :
    ∃ q : V ≃ W, ∀ x, p (i x) = j (q x) := by
  choose q hq using f
  have bij : Function.Bijective q := by
    constructor
    · intro x y e
      apply hi
      apply p.injective
      rw [hq,hq,e]
    intro y
    obtain ⟨x,hx⟩ := g y
    exact ⟨x,hj ((hq x).symm.trans hx)⟩
  exact ⟨Equiv.ofBijective q bij,hq⟩

namespace PermSum
open Sum
variable {R : V → V → Prop} {S : W → W → Prop} {T : V ⊕ W → V ⊕ W → Prop}

theorem split (p : Equiv.Perm (V ⊕ W)) (h : ∀ z, (p z).isLeft = z.isLeft) :
    ∃ a : Equiv.Perm V, ∃ b : Equiv.Perm W, p = a.sumCongr b := by
  obtain ⟨a,ha⟩ := on_summand p inl inl inl_injective inl_injective
    (fun x => ⟨_,(inl_getLeft _ (h (inl x))).symm⟩) (by
      intro x
      obtain ⟨y,hy⟩ := p.surjective (inl x)
      cases y with
      | inl y => exact ⟨y,hy⟩
      | inr y => simpa [hy] using h (inr y))
  obtain ⟨b,hb⟩ := on_summand p inr inr inr_injective inr_injective
    (fun y => ⟨_,(inr_getRight _ (isLeft_eq_false.mp (h (inr y)))).symm⟩) (by
      intro y
      obtain ⟨x,hx⟩ := p.surjective (inr y)
      cases x with
      | inr x => exact ⟨x,hx⟩
      | inl x => simpa [hx] using h (inl x))
  exact ⟨a,b,Equiv.ext (by rintro (x | y); exact ha x; exact hb y)⟩

theorem group_eq (b : Prop)
    (l : ∀ x y, T (inl x) (inl y) ↔ R x y)
    (r : ∀ u v, T (inr u) (inr v) ↔ S u v)
    (lr : ∀ x y, T (inl x) (inr y) ↔ b) (rl : ∀ y x, T (inr y) (inl x) ↔ b)
    (h : ∀ p ∈ relGroup T, ∀ z, (p z).isLeft = z.isLeft) :
    relGroup T = permSum (relGroup R) (relGroup S) := by
  ext p
  constructor
  · intro hp
    obtain ⟨a,c,rfl⟩ := split p (h p hp)
    exact ⟨(⟨a,fun x y => (l x y).symm.trans ((hp _ _).trans (l _ _))⟩,
      ⟨c,fun x y => (r x y).symm.trans ((hp _ _).trans (r _ _))⟩),rfl⟩
  rintro ⟨⟨a,c⟩,rfl⟩
  rintro (x|x) (y|y)
  · exact (l x y).trans ((a.property x y).trans (l _ _).symm)
  · exact (lr x y).trans (lr _ _).symm
  · exact (rl x y).trans (rl _ _).symm
  exact (r x y).trans ((c.property x y).trans (r _ _).symm)

end PermSum

end
end Xu
