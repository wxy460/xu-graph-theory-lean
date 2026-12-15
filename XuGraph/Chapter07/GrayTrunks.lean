import XuGraph.Chapter07.GrayLoose

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace Flags.Cubic
variable {V W A B E : Type} {G : UGraph V E} {R : V → W → Prop} {F : V → V → Prop}
  {x y z u v : V} {a b : W} {i j k m n : ℕ}
variable {K : Type} [Group K] {p : K →* Equiv.Perm V} {q : K →* Equiv.Perm W}
variable {I J : Type} {v₀ : I → V} {w₀ : J → W}

structure Trunks (p : K →* Equiv.Perm V) (f : I → V) : Prop where
  inj : Function.Injective (rowMap p f)
  all : ∀ x, Loose p x ↔ ∃ i g, p g (f i) = x

theorem FreeOn.multiple (a : FreeOn p) :
    ∃ n : ℕ, Nat.card V = n * Nat.card K := by
  letI := MulAction.compHom V p
  have s : ∀ x : V, MulAction.stabilizer K x = ⊥ := by
    intro x
    exact eq_bot_iff.mpr fun g u => (loose_iff.mp (a x)) g u
  exact ⟨_,(Nat.card_congr (MulAction.selfEquivOrbitsQuotientProd s)).trans
    (Nat.card_prod _ _)⟩

theorem FreeOn.trunks {f : I → V} (u : FreeOn p) (a : Chart p f) : Trunks p f := by
  refine ⟨a.1,fun x => ⟨fun _ => ?_,fun _ => u x⟩⟩
  obtain ⟨⟨i,g⟩,h⟩ := a.2 x
  exact ⟨i,g,h⟩

theorem trunks [Finite K] [Finite V] (p : K →* Equiv.Perm V) :
    ∃ n, ∃ f : Fin n → V, Trunks p f := by
  obtain ⟨n,h⟩ := (loose_free p).multiple
  obtain ⟨v,c⟩ := (loose_free p).chart h
  refine ⟨n,Subtype.val ∘ v,Subtype.val_injective.comp c.1,fun x => ⟨fun k => ?_,?_⟩⟩
  · obtain ⟨⟨i,g⟩,e⟩ := c.2 ⟨x,k⟩
    exact ⟨i,g,congrArg Subtype.val e⟩
  rintro ⟨i,g,rfl⟩
  exact (loose_move _ _ _).mpr (v i).property

theorem Trunks.loose (u : Trunks p v₀) (i : I) : Loose p (v₀ i) :=
  (u.all _).mpr ⟨i,1,by simp⟩

theorem Trunks.unique (u : Trunks p v₀) {i j : I} {g t : K}
    (e : p g (v₀ i) = p t (v₀ j)) : i = j ∧ g = t :=
  Prod.mk.inj (@u.inj (i,g) (j,t) e)

def Trunks.equiv (u : Trunks p v₀) : I × K ≃ Subtype (Loose p) := by
  apply Equiv.ofBijective (fun b => ⟨rowMap p v₀ b,(u.all _).mpr ⟨b.1,b.2,rfl⟩⟩)
  refine ⟨fun _ _ e => u.inj (congrArg Subtype.val e),fun x => ?_⟩
  obtain ⟨i,g,t⟩ := (u.all x.val).mp x.property
  exact ⟨(i,g),Subtype.ext t⟩

theorem Trunks.size [Finite V] (u : Trunks p v₀) :
    Nat.card I * Nat.card K ≤ Nat.card V := by
  rw [← Nat.card_prod]
  exact Nat.card_le_card_of_injective _ u.inj

theorem Trunks.renumber (u : Trunks p v₀) (e : J ≃ I) :
    Trunks p (v₀ ∘ e) := by
  refine ⟨u.inj.comp (Equiv.prodCongr e (Equiv.refl K)).injective,fun x => ?_⟩
  rw [u.all]
  exact e.surjective.exists

theorem Trunks.translate (u : Trunks p v₀) (c : I → K) :
    Trunks p (fun i => p (c i) (v₀ i)) := by
  constructor
  · rintro ⟨i,g⟩ ⟨j,k⟩ h
    change p g (p (c i) (v₀ i)) = p k (p (c j) (v₀ j)) at h
    have b : p (g*c i) (v₀ i) = p (k*c j) (v₀ j) := by simpa using h
    obtain ⟨rfl,m⟩ := u.unique b
    exact Prod.ext rfl (mul_right_cancel m)
  intro x
  rw [u.all]
  constructor
  · rintro ⟨i,g,rfl⟩
    exact ⟨i,g*(c i)⁻¹,by simp⟩
  rintro ⟨i,g,rfl⟩
  exact ⟨i,g*c i,by simp⟩

end Flags.Cubic

end
end Xu
