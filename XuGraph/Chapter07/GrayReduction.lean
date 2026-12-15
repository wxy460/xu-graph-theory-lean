import XuGraph.Chapter07.GraySymmetric

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace Flags.Cubic
variable {V W A B E : Type} {G : UGraph V E} {R : V → W → Prop} {F : V → V → Prop}
  {x y z u v : V} {a b : W} {i j k m n : ℕ}

variable [Finite V] [Finite W]

theorem Board.eight (h : Board R) (s : Nat.card V < 27) :
    Nat.card V ∈ ({4,8,12,15,16,20,21,24} : Finset ℕ) := by
  have sep : ∀ m : ℕ, 3 ≤ m → m < 27 →
      m ∈ ({4,8,12,15,16,20,21,24} : Finset ℕ) ∨ m = 3 ∨ m = 9 ∨ m = 6 ∨ m = 18 ∨
      m = 5^2 ∨ (Nat.Prime m ∧ 3 < m) ∨ (Nat.Prime (m/2) ∧ 3 < m/2 ∧ m = 2*(m/2)) := by
    intro n l b
    interval_cases n <;> decide
  rcases sep _ h.small s with w|w|w|w|w|w|⟨i,j⟩|⟨i,j,r⟩
  · exact w
  · exact (h.not_three w).elim
  · exact (h.not_nine w).elim
  · exact (h.not_twice_power (n := 1) w).elim
  · exact (h.not_twice_power (n := 2) w).elim
  · exact (h.not_square (by decide : Nat.Prime 5) (by decide) w).elim
  · exact (h.not_prime i j rfl).elim
  exact (h.not_twice_prime i j r).elim

abbrev OneSide (F : V → V → Prop) (x : V) :=
  {y : Part F x // PointSimilar (partRel F x) ⟨x,Relation.ReflTransGen.refl⟩ y}

abbrev OtherSide (F : V → V → Prop) (x : V) :=
  {y : Part F x // ¬PointSimilar (partRel F x) ⟨x,Relation.ReflTransGen.refl⟩ y}

def partBoard (F : V → V → Prop) (x : V) : OneSide F x → OtherSide F x → Prop :=
  panel (partRel F x) (PointSimilar (partRel F x) ⟨x,Relation.ReflTransGen.refl⟩)

omit [Finite V] in
theorem CubicPair.board (h : CubicPair F) (x : V) : Board (partBoard F x) :=
  panel_of (component h x) _

theorem CubicPair.parts (h : CubicPair F) (x : V) :
    Nat.card (Part F x) = 2 * Nat.card (OneSide F x) := by
  have e : Nat.card (OneSide F x ⊕ OtherSide F x) = Nat.card (Part F x) :=
    Nat.card_congr (Equiv.sumCompl _)
  rw [Nat.card_sum] at e
  have u : Nat.card (OneSide F x) = Nat.card (OtherSide F x) := (h.board x).equal
  omega

omit [Finite V] in
theorem component_bound [Fintype V] [Fintype E] [DecidableEq V]
    (s : G.Simple) (r : G.Regular 3) (t : G.Semisymmetric) (x : V) (b : G.order < 54) :
    Nat.card (Part G.Adj x) ∈ ({8,16,24,30,32,40,42,48} : Finset ℕ) := by
  have h := of_semisymmetric s r t
  have f : Nat.card (Part G.Adj x) ≤ Nat.card V :=
    Nat.card_le_card_of_injective _ Subtype.val_injective
  have j := h.parts x
  rw [Nat.card_eq_fintype_card (α := V)] at f
  unfold UGraph.order at b
  have k := (h.board x).eight (by omega)
  simp only [Finset.mem_insert,Finset.mem_singleton] at k ⊢
  omega

end Flags.Cubic

end
end Xu
