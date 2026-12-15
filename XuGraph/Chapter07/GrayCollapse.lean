import XuGraph.Chapter07.GrayAnchored

namespace Xu
open Finset
section
namespace Flags.Cubic
variable {V W A B E : Type} {G : UGraph V E} {R : V → W → Prop} {F : V → V → Prop}
  {x y z u v : V} {i j k m n : ℕ}
variable {K : Type} [Group K] {p : K →* Equiv.Perm V} {q : K →* Equiv.Perm W}
variable {x₀ : Fin m → V} {y₀ : Fin n → W} {C : Fin m → Fin n → ℕ}
variable {I : Type}
variable {r : Supply R p q x₀ y₀ C} {e f : Letter m n} {g u : K}
variable {P : Layout I m n} {s : Bool}
variable {J : Type} {H : Type} [Group H] {w : Wiring I m n} {α : K ≃* H} {f₀ : I → K} {f₁ : I → H}
variable {N : ℕ} {W₀ : Wiring (Fin N) m n} {pool : Kind → List K}

inductive Witness (I K : Type)
  | split (f : K → Bool) (b : K)
  | swap (π : I → I) (σ : K → K) (d : I → K)

namespace Witness

def Valid (P : Layout I m n) (f : I → K) : Witness I K → Prop
  | .split a b => a b ≠ a 1 ∧ ∀ (s : Bool) i t g, a (g * P.gain f s i t) = a g
  | .swap π σ d =>
    (∀ i, π (π i) = i) ∧ (∀ g h, σ (g * h) = σ g * σ h) ∧ (∀ g h, σ g = σ h → g = h) ∧
    ∀ s i t, ∃ v, π (P.along s i t) = P.along (!s) (π i) v ∧
      σ (P.gain f s i t) * d (P.along s i t) = d i * P.gain f (!s) (π i) v

instance [DecidableEq I] [Fintype I] [DecidableEq K] [Fintype K]
    (P : Layout I m n) (f : I → K) (w : Witness I K) : Decidable (w.Valid P f) := by
  cases w <;> simp only [Valid] <;> infer_instance

def flipEdge (π : I → I) (σ : K → K) (d : I → K) (x : I × K) :=
  (π x.1,σ x.2 * d x.1)

theorem onto [Finite K] {π : I → I} {σ : K → K} (d : I → K)
    (a : ∀ i, π (π i) = i) (b : ∀ g h, σ g = σ h → g = h) :
    Function.Surjective (flipEdge π σ d) := by
  have j : Function.Injective σ := fun _ _ e => b _ _ e
  rintro ⟨i,g⟩
  obtain ⟨h,e⟩ := Finite.surjective_of_injective j (g * (d (π i))⁻¹)
  exact ⟨(π i,h),Prod.ext (a i) (by simp [flipEdge,e])⟩

theorem obstruct [Finite V] [Finite W] [Nonempty I] [Finite K] (h : Board R)
    {u : Witness I K} (b : u.Valid P f₀) : ¬Plays R (P.moves f₀) := by
  intro p
  cases u with
  | split a c =>
    obtain ⟨i⟩ := ‹Nonempty I›
    exact b.1 (p.constant h (fun x => a x.2) (fun s x t => b.2 s x.1 t x.2) (i,c) (i,1))
  | swap π σ d =>
    obtain ⟨m,r,u,z⟩ := b
    apply p.exchange h (onto d m u)
    rintro s ⟨i,g⟩ t
    obtain ⟨v,o,j⟩ := z s i t
    refine ⟨v,Prod.ext o ?_⟩
    change σ (g * P.gain f₀ s i t) * d (P.along s i t) = (σ g * d i) * P.gain f₀ (!s) (π i) v
    rw [r,mul_assoc,j,mul_assoc]

variable [DecidableEq I] [Fintype I] [DecidableEq K] [Fintype K]

def verify (P : Layout (Fin N) m n) :
    List (List K) → List (Witness (Fin N) K) → Bool
  | [], [] => true
  | l::ls, u::us => decide (u.Valid P (unpack l)) && verify P ls us
  | _, _ => false

theorem verified [Finite V] [Finite W] [NeZero N] (h : Board R) {ls : List (List K)}
    {us : List (Witness (Fin N) K)} (b : verify W₀.toLayout ls us = true)
    (a : ∃ l ∈ ls, Plays R (W₀.moves (unpack l))) : False := by
  induction ls generalizing us with
  | nil => simp at a
  | cons l ls ih =>
    cases us with
    | nil => contradiction
    | cons u us =>
      rw [verify,Bool.and_eq_true,decide_eq_true_eq] at b
      obtain ⟨k,z,v⟩ := a
      rcases List.mem_cons.mp z with rfl|z
      · exact obstruct h b.1 v
      exact ih b.2 ⟨k,z,v⟩

end Witness

end Flags.Cubic

end
end Xu
