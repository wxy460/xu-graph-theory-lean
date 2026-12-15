import XuGraph.Chapter02.Computation.Numbering

namespace Xu.Complexity.Stack

open Function Polynomial
variable {A B : Type} {Γ : Context A} {Δ : Context B} {f g : A → Word}
  {s : Store} {i j k n m : ℕ} {b : Bool}
variable {u v : A → ℕ} {p : Polynomial ℕ} {r : B → A}
open scoped Classical
noncomputable section
variable {P Q : A → Prop}
variable {F G : A → (ℕ → Bool) → Prop} {q : Polynomial ℕ}
variable {α β γ : Type} {f₀ : A → Valuation → α} {g₀ : A → Valuation → β}
namespace Lanes
open Xu.Decision
variable {L : LiteralTable} {w : Valuation}
  {j : Fin (m+1)} {i : Fin (n+1)} {c : Fin n}
open Base
variable {σ : Equiv.Perm (Node n m)} {a b : Node n m}

def endPoint (n : ℕ) (x : Address) :=
  x.tag = 0 ∧ x.col = 0 ∨ x.tag = 2 ∧ x.col = n

def inRow (x y : Address) :=
  (x.tag = 1 ∧ (y.tag = 0 ∨ y.tag = 2) ∧ y.col = x.col) ∨
  (x.tag = 2 ∧ y.tag = 0 ∧ x.col+1 = y.col)

def visit (m : ℕ) (L : LiteralTable) (x y : Address) (b : Bool) :=
  y.tag = 4 ∧ x.line < m ∧
    (x.tag = 2 ∧ x.col = y.col ∧ L y.col x.line b ∨
     x.tag = 0 ∧ x.col = y.col+1 ∧ L y.col x.line (!b))

def neighbor (n m : ℕ) (L : LiteralTable) (x y : Address) :=
  x.tag = 3 ∧ endPoint n y ∧ y.line = x.line ∨
  y.tag = 3 ∧ endPoint n x ∧ y.line = forward (m+1) x.line ∨
  y.line = x.line ∧ (inRow x y ∨ inRow y x) ∨
  visit m L x y true ∨ visit m L y x false

theorem neighbor_iff (x y : Node n m) :
    neighbor n m L (address x) (address y) ↔ move L x y := by
  rcases x with (⟨j⟩|⟨j,i⟩|⟨j,i⟩|⟨j,i⟩)|c <;>
    rcases y with (⟨k⟩|⟨k,t⟩|⟨k,t⟩|⟨k,t⟩)|d <;>
    simp [move,along,enter,leave,neighbor,address,endPoint,inRow,visit,
      bump,Fin.ext_iff,-Fin.val_eq_zero_iff]
  all_goals grind

def arcAt (n m : ℕ) (L : LiteralTable) (x y : ℕ) :=
  neighbor n m L (decode n m x) (decode n m y)

theorem arc_iff (x y : Node n m) :
    arcAt n m L (number n m x).val (number n m y).val ↔ move L x y := by
  rw [arcAt,decoded,decoded,neighbor_iff]

def matrixArc (n m : ℕ) (L : LiteralTable) (x y : Fin (total n m)) :=
  arcAt n m L x.val y.val

theorem matrix_tour (n m : ℕ) (L : LiteralTable) :
    Tour (matrixArc n m L) ↔ Tour (move (n := n) (m := m) L) := by
  letI : Nonempty (Fin (total n m)) := ⟨number n m (.inl (door 0))⟩
  exact (tour_equiv (number n m) (fun x y => (arc_iff x y).symm)).symm

end Lanes

end

end Xu.Complexity.Stack
