import XuGraph.Chapter07.GrayChoosePair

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

inductive Letter (m n : ℕ)
  | bond (i : Fin m) (j : Fin n) (t : Bool)
  | east (i : Fin m) (t : Bool)
  | west (j : Fin n) (t : Bool)
  deriving DecidableEq, Repr

def Legal (C : Fin m → Fin n → ℕ) : Letter m n → Prop
  | .bond i j t => SmallIndex t (C i j)
  | .east i t => SmallIndex t (3 - ∑ j, C i j)
  | .west j t => SmallIndex t (3 - ∑ i, C i j)

instance (C : Fin m → Fin n → ℕ) (e : Letter m n) : Decidable (Legal C e) := by
  cases e <;> unfold Legal SmallIndex <;> exact Nat.decLt _ _

structure Supply (R : V → W → Prop) (p : K →* Equiv.Perm V) (q : K →* Equiv.Perm W)
    (x₀ : Fin m → V) (y₀ : Fin n → W) (C : Fin m → Fin n → ℕ) where
  base : Matches R p q x₀ y₀ C
  edge : Fin m → Fin n → Bool → K
  east : Fin m → Bool → W
  west : Fin n → Bool → V
  bond_ok : ∀ i j, Selected (fun g => R (x₀ i) (q g (y₀ j))) (edge i j)
  first : ∀ i j, R (x₀ i) (y₀ j) → edge i j false = 1
  east_ok : ∀ i, Selected (fun y => R (x₀ i) y ∧ ¬Loose q y) (east i)
  west_ok : ∀ j, Selected (fun x => R x (y₀ j) ∧ ¬Loose p x) (west j)
  east_card : ∀ i, Nat.card (Tip R q (x₀ i)) = 3 - ∑ j, C i j
  west_card : ∀ j, Nat.card (Tip (flip R) p (y₀ j)) = 3 - ∑ i, C i j

theorem Matches.supply [Finite V] [Finite W] [Finite K] (a : Matches R p q x₀ y₀ C)
    (d : Paired R p q) (h : Board R) : Nonempty (Supply R p q x₀ y₀ C) := by
  choose edge b c using fun i j => select_two (fun g => R (x₀ i) (q g (y₀ j))) 1
  choose east e using fun i => tip_pick (q := q) h (x₀ i)
  choose west w using fun j => tip_pick (q := p) h.turn (y₀ j)
  refine ⟨a,edge,east,west,b,fun i j k => c i j (by simpa using k),e,w,?_,?_⟩
  · intro i
    have t := a.slots h i
    omega
  intro j
  have t := (a.turn d).slots h.turn j
  change (∑ i, C i j) + _ = 3 at t
  omega

namespace Supply
variable (r : Supply R p q x₀ y₀ C)

def src : Letter m n → V
  | .bond i _ _ => x₀ i
  | .east i _ => x₀ i
  | .west j t => r.west j t

def dst : Letter m n → W
  | .bond i j t => q (r.edge i j t) (y₀ j)
  | .east i t => r.east i t
  | .west j _ => y₀ j

include r

theorem key {i : Fin m} {j : Fin n} {t : Bool} (u : Legal C (.bond i j t)) :
    SmallIndex t (weight R q (x₀ i) (y₀ j)) := by rw [r.base.cell]; exact u

theorem east_key {i : Fin m} {t : Bool} (u : Legal C (.east i t)) :
    SmallIndex t (Nat.card (Tip R q (x₀ i))) := by rw [r.east_card]; exact u

theorem west_key {j : Fin n} {t : Bool} (u : Legal C (.west j t)) :
    SmallIndex t (Nat.card (Tip (flip R) p (y₀ j))) := by rw [r.west_card]; exact u

theorem related {e : Letter m n} (l : Legal C e) : R (r.src e) (r.dst e) := by
  cases e with
  | bond i j t => exact (r.bond_ok i j).valid t (r.key l)
  | east i t => exact ((r.east_ok i).valid t (r.east_key l)).1
  | west j t => exact ((r.west_ok j).valid t (r.west_key l)).1

end Supply

end Flags.Cubic

end
end Xu
