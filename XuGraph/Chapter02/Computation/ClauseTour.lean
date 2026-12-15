import XuGraph.Chapter02.Computation.Orientation
import XuGraph.Chapter02.Computation.Traversal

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

def readDirection (σ : Equiv.Perm (Node n m)) : Valuation :=
  fun i => if t : i < m+1 then bit (Rightward σ ⟨i,t⟩ 0) else false

theorem Points.read (h : Points L σ) (j : Fin (m+1)) (i : Fin (n+1)) :
    readDirection σ j = true ↔ Rightward σ j i := by
  rw [h.constant]
  rw [readDirection,dif_pos j.isLt,bit_true]

theorem Points.east (h : Points L σ)
    (a : σ (E j i) = .inr c) : readDirection σ j = true := by
  apply (h.read j i).mpr
  rcases h.orient j i with d|d
  · exact d
  have t := (σ.symm_apply_eq.mp d.2).symm
  rw [a] at t
  contradiction

theorem Points.west (h : Points L σ)
    (a : σ (W j i) = .inr c) : readDirection σ j = false := by
  apply Bool.eq_false_iff.mpr
  intro t
  have u := σ.symm_apply_eq.mp ((h.read j i).mp t).2
  rw [a] at u
  contradiction

theorem Points.satisfies (h : Points L σ) : Satisfied n m L (readDirection σ) := by
  intro k hk
  let c : Fin n := ⟨k,hk⟩
  obtain ⟨a,e⟩ := σ.surjective (.inr c)
  have u := h.2 a
  rw [e] at u
  rcases a with (⟨j⟩|⟨j,t⟩|⟨j,t⟩|⟨j,t⟩)|d <;> simp only [move,enter] at u
  · exact ⟨j.val,u.2.1,by rw [h.west e];exact u.2.2⟩
  exact ⟨j.val,u.2.1,by rw [h.east e];exact u.2.2⟩

theorem clause_tour (n m : ℕ) (L : LiteralTable) :
    Tour (move (n := n) (m := m) L) ↔ ∃ w, Satisfied n m L w := by
  refine ⟨fun h => ?_,fun ⟨_,a⟩ => tour_of_sat a⟩
  obtain ⟨σ,c⟩ := permutation_iff.mp h
  exact ⟨readDirection σ,Points.satisfies c⟩

end Lanes

end

end Xu.Complexity.Stack
