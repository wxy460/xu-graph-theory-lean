import XuGraph.Chapter07.GrayStabilizers

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace Flags.Cubic
variable {V W A B E : Type} {G : UGraph V E} {R : V → W → Prop} {F : V → V → Prop}
  {x y z u v : V} {a b : W} {i j k m n : ℕ}
variable {K : Type} [Group K] {p : K →* Equiv.Perm V} {q : K →* Equiv.Perm W}
variable {x₀ : Fin m → V} {y₀ : Fin n → W} {C : Fin m → Fin n → ℕ}
variable {I : Type}

def SmallIndex (t : Bool) (n : ℕ) := t.toNat < n

structure Selected (P : A → Prop) (f : Bool → A) : Prop where
  valid : ∀ b, SmallIndex b (Nat.card (Subtype P)) → P (f b)
  distinct : SmallIndex true (Nat.card (Subtype P)) → f true ≠ f false

theorem Selected.inj {P : A → Prop} {f : Bool → A} (d : Selected P f) {b c : Bool}
    (l : SmallIndex b (Nat.card (Subtype P))) (r : SmallIndex c (Nat.card (Subtype P)))
    (e : f b = f c) : b = c := by
  cases b <;> cases c
  · rfl
  · exact (d.distinct r e.symm).elim
  · exact (d.distinct l e).elim
  rfl

theorem select_two [Finite A] (P : A → Prop) (a : A) :
    ∃ f, Selected P f ∧ (P a → f false = a) := by
  by_cases i : ∃ x, P x
  · obtain ⟨x,b,r⟩ : ∃ x, P x ∧ (P a → x = a) := by
      by_cases k : P a
      · exact ⟨a,k,fun _ => rfl⟩
      obtain ⟨x,t⟩ := i
      exact ⟨x,t,fun j => (k j).elim⟩
    by_cases j : ∃ y, P y ∧ y ≠ x
    · obtain ⟨y,m,z⟩ := j
      exact ⟨fun t => if t then y else x,⟨by rintro (_|_) _; exact b;exact m,fun _ => z⟩,r⟩
    push Not at j
    haveI : Subsingleton (Subtype P) :=
      ⟨fun u v => Subtype.ext ((j _ u.property).trans (j _ v.property).symm)⟩
    have k : Nat.card (Subtype P) ≤ 1 := Finite.card_le_one_iff_subsingleton.mpr inferInstance
    exact ⟨fun _ => x,⟨fun _ _ => b,fun a => (k.not_gt a).elim⟩,r⟩
  haveI : IsEmpty (Subtype P) := ⟨fun t => i ⟨_,t.property⟩⟩
  refine ⟨fun _ => a,⟨?_,?_⟩,fun _ => rfl⟩ <;> simp [SmallIndex]

theorem tip_pick [Finite W] (h : Board R) (x : V) :
    ∃ f, Selected (fun y => R x y ∧ ¬Loose q y) f := by
  obtain ⟨a,_⟩ := h.exists_right x
  obtain ⟨f,j,_⟩ := select_two (fun y => R x y ∧ ¬Loose q y) a
  exact ⟨f,j⟩

end Flags.Cubic

end
end Xu
