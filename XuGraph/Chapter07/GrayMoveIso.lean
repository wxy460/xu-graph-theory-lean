import XuGraph.Chapter07.GraySmallGroups

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace Flags.Cubic
variable {V W A B E : Type} {G : UGraph V E} {R : V → W → Prop} {F : V → V → Prop}
  {x y z u v : V} {i j k m n : ℕ}
variable {K : Type} [Group K] {p : K →* Equiv.Perm V} {q : K →* Equiv.Perm W}
variable {x₀ : Fin m → V} {y₀ : Fin n → W} {C : Fin m → Fin n → ℕ}
variable {I : Type}
variable {r : Supply R p q x₀ y₀ C} {e f : Letter m n} {g u : K}
variable {P : Layout I m n} {s : Bool}
variable {J : Type} {H : Type} [Group H] {w : Wiring I m n} {α : K ≃* H} {f₀ : I → K} {f₁ : I → H}

theorem Plays.relabel {D : Bool → I → Bool → I} {F : Bool → J → Bool → J}
    (r : Plays R D) (a : I ≃ J)
    (e : ∀ s i, ∃ p : Equiv.Perm Bool, ∀ t, a (D s i t) = F s (a i) (p t)) : Plays R F := by
  obtain ⟨l,k⟩ := r
  refine ⟨a.symm.trans l,?_,?_,?_⟩
  · intro s j t
    obtain ⟨i,rfl⟩ := a.surjective j
    obtain ⟨p,u⟩ := e s i
    obtain ⟨v,rfl⟩ := p.surjective t
    rw [← u]
    simpa using k.meet s i v
  · intro s j t
    obtain ⟨i,rfl⟩ := a.surjective j
    obtain ⟨p,u⟩ := e s i
    obtain ⟨v,rfl⟩ := p.surjective t
    rw [← u]
    simpa using k.move s i v
  intro s j
  obtain ⟨i,rfl⟩ := a.surjective j
  obtain ⟨p,u⟩ := e s i
  apply (a.symm.trans l).injective.ne
  rw [← p.apply_symm_apply false,← p.apply_symm_apply true,← u,← u]
  apply a.injective.ne
  have v := p.symm.injective.ne (by decide : false ≠ true)
  cases b : p.symm false <;> cases d : p.symm true <;>
    first | exact k.two s i | exact (k.two s i).symm | exact (v (b.trans d.symm)).elim

def Compatible (w : Wiring I m n) (α : K ≃* H) (f : I → K) (g : I → H) :=
  ∀ i, α (f i) = g i ∨ (w.letter i).core = false ∧ α (f i) = (g i)⁻¹

namespace Compatible
variable (a : Compatible w α f₀ f₁)
include a

theorem bias (i : I) :
    α ((w.letter i).bias (f₀ i)) = (w.letter i).bias (f₁ i) := by
  unfold Letter.bias
  rcases a i with h|⟨h,_⟩
  · split <;> simp [h]
  simp [h]

theorem transfer (z : w.Sound C) (s : Bool) (i : I) :
    ∃ p : Equiv.Perm Bool, ∀ t, w.along s i t = w.along s i (p t) ∧
      α (w.gain f₀ s i t) = w.gain f₁ s i (p t) := by
  by_cases k : (w.letter i).seat s = none
  · have r := z.1.2.2 s i
    rw [k] at r
    rcases a i with d|⟨_,d⟩
    · refine ⟨Equiv.refl _,?_⟩
      rintro (_|_) <;> simp [Layout.gain,changeBy,spinBy,k,d]
    refine ⟨Equiv.swap false true,?_⟩
    rintro (_|_) <;> simp [Layout.gain,changeBy,spinBy,k,d,r false,r true]
  refine ⟨Equiv.refl _,fun t => ⟨rfl,?_⟩⟩
  cases s <;> simp [Layout.gain,changeBy,k,a.bias]

theorem plays (z : w.Sound C) (r : Plays R (w.moves f₀)) : Plays R (w.moves f₁) := by
  apply r.relabel ((Equiv.refl I).prodCongr α.toEquiv)
  rintro s ⟨i,g⟩
  obtain ⟨b,u⟩ := a.transfer z s i
  exact ⟨b,fun t => Prod.ext (u t).1
    ((map_mul α _ _).trans (congrArg (α g * ·) (u t).2))⟩

end Compatible

end Flags.Cubic

end
end Xu
