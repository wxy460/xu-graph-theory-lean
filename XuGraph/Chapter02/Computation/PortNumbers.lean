import XuGraph.Chapter02.Computation.Neighbors
import XuGraph.Chapter01.HamiltonPorts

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


open Slot

def slotNum : Slot ≃ Fin 4 where
  toFun
    | .entry => 0
    | first => 1
    | second => 2
    | exit => 3
  invFun i := if i = 0 then .entry else if i = 1 then first else if i = 2 then second else exit
  left_inv := by intro i;cases i <;> rfl
  right_inv := by intro i;fin_cases i <;> rfl

def portNum (N : ℕ) : Port (Fin N) ≃ Fin (N*4) :=
  (Equiv.prodCongr (Equiv.refl _) slotNum).trans finProdFinEquiv

variable {N : ℕ}

theorem port_val (x : Fin N) (s : Slot) :
    (portNum N (x,s)).val = (slotNum s).val + 4*x.val := rfl

theorem port_div (x : Fin N) (s : Slot) : (portNum N (x,s)).val / 4 = x.val := by
  rw [port_val,Nat.add_mul_div_left _ _ (by decide : 0 < 4),
    Nat.div_eq_of_lt (slotNum s).isLt,zero_add]

theorem port_mod (x : Fin N) (s : Slot) :
    (portNum N (x,s)).val % 4 = (slotNum s).val := by
  rw [port_val,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (slotNum s).isLt]

def linkAt (R : ℕ → ℕ → Prop) (i j : ℕ) :=
  i/4 = j/4 ∧ i%4+1 = j%4 ∨ i%4 = 3 ∧ j%4 = 0 ∧ R (i/4) (j/4)

def edgeAt (R : ℕ → ℕ → Prop) (i j : ℕ) := linkAt R i j ∨ linkAt R j i

theorem link_eq (R : ℕ → ℕ → Prop) (x y : Port (Fin N)) :
    linkAt R (portNum N x).val (portNum N y).val ↔ link (fun x y : Fin N => R x.val y.val) x y := by
  obtain ⟨x,i⟩ := x
  obtain ⟨y,j⟩ := y
  simp only [linkAt,port_div,port_mod]
  cases i <;> cases j <;> simp [link,slotNum,Fin.val_inj]

theorem edge_loop (R : ℕ → ℕ → Prop) (i : ℕ) : ¬edgeAt R i i := by
  simp only [edgeAt,linkAt]
  omega

theorem port_tour [NeZero N] (R : ℕ → ℕ → Prop) :
    Tour (fun x y : Fin (N*4) => edgeAt R x.val y.val) ↔ Tour (fun x y : Fin N => R x.val y.val) := by
  symm
  rw [← ports_iff]
  exact tour_equiv (portNum N) (by intro x y;rw [edgeAt,link_eq,link_eq];rfl)

end Lanes

end

end Xu.Complexity.Stack
