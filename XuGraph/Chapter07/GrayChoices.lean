import XuGraph.Chapter07.GrayMoveIso

namespace Xu
open Finset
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

namespace Wiring

theorem Admits.transfer (u : w.Admits f₀) (α : K ≃* H) : w.Admits (α ∘ f₀) := by
  intro i
  have t := u i
  cases e : w.code i <;> rw [e] at t <;> simp [Kind.allows] at t ⊢
  · exact t
  · exact t
  exact ⟨t.1,by rw [← map_pow,t.2,map_one]⟩

theorem Excluded.pull (z : w.Sound C) (α : K ≃* H) (e : w.Excluded H) : w.Excluded K := by
  rintro _ _ _ _ _ h ⟨f,u,t⟩
  have b : Compatible w α f (α ∘ f) := fun _ => Or.inl rfl
  exact e h ⟨_,u.transfer α,b.plays z t⟩

end Wiring

def Choices (pool : Kind → List K) :=
  ∀ (k : Kind) (x : K), k.allows x → ∃ y ∈ pool k, x = y ∨ k = .branch ∧ x = y⁻¹

theorem Letter.branch_eq {a : Places m n} (u : e.kind a = .branch) : e.core = false := by
  unfold Letter.kind at u
  split at u
  · contradiction
  split at u
  · contradiction
  split at u
  · contradiction
  simpa using ‹¬e.core = true›

def Rare (w : Wiring I m n) (pool : Kind → List K) (f : I → K) :=
  ∀ i, f i ∈ pool (w.code i)

theorem Choices.select {pool : Kind → List K} (a : Choices pool) (z : w.Sound C)
    (u : w.Admits f₀) (p : Plays R (w.moves f₀)) :
    ∃ g, Rare w pool g ∧ Plays R (w.moves g) := by
  choose f k l using fun i => a _ _ (u i)
  have c : Compatible w (MulEquiv.refl K) f₀ f := by
    intro i
    exact (l i).imp_right fun t => ⟨Letter.branch_eq t.1,t.2⟩
  exact ⟨_,k,c.plays z p⟩

def P5 : Kind → List (Phase 5)
  | .locked => [1]
  | .extra => (List.finRange 5).map (fun i => Multiplicative.ofAdd i)
  | .twin => [1,2,3,4].map Multiplicative.ofAdd
  | .branch => []

def P9 : Kind → List (Phase 9)
  | .locked => [1]
  | .extra => (List.finRange 9).map (fun i => Multiplicative.ofAdd i)
  | .twin => [1,2,3,4,5,6,7,8].map Multiplicative.ofAdd
  | .branch => [Multiplicative.ofAdd 3]

def pair3 (a b : ZMod 3) : Plane := (Multiplicative.ofAdd a, Multiplicative.ofAdd b)

def P33 : Kind → List Plane
  | .locked => [1]
  | .extra => (List.finRange 3).flatMap fun a => (List.finRange 3).map fun b => pair3 a b
  | .twin => [pair3 1 0,pair3 2 0,pair3 0 1,pair3 1 1,pair3 2 1,pair3 0 2,pair3 1 2,pair3 2 2]
  | .branch => [pair3 1 0,pair3 0 1,pair3 1 1,pair3 2 1]

theorem check_choices [DecidableEq K] {pool : Kind → List K}
    (h : ∀ (k : Kind) (x : K), k.allows x → (pool k).any (fun y =>
      decide (x = y ∨ k = Kind.branch ∧ x = y⁻¹)) = true) : Choices pool := by
  intro k x s
  simpa using h k x s

theorem P5_checked : Choices P5 := by
  apply check_choices
  intro k
  cases k <;> simp only [Kind.allows] <;> decide +kernel

theorem P9_checked : Choices P9 := by
  apply check_choices
  intro k
  cases k <;> simp only [Kind.allows] <;> decide +kernel

theorem P33_checked : Choices P33 := by
  apply check_choices
  intro k
  cases k <;> simp only [Kind.allows] <;> decide +kernel

end Flags.Cubic

end
end Xu
