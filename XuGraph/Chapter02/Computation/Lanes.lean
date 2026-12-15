import XuGraph.Chapter02.Computation.Detours
import XuGraph.Chapter02.Computation.VisitOrder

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

inductive Base (n m : ℕ)
  | door (j : Fin (m+1))
  | west (j : Fin (m+1)) (i : Fin (n+1))
  | core (j : Fin (m+1)) (i : Fin (n+1))
  | east (j : Fin (m+1)) (i : Fin (n+1))
  deriving DecidableEq, Fintype

open Base

instance : Nonempty (Base n m) := ⟨door 0⟩

abbrev Node (n m : ℕ) := Base n m ⊕ Fin n

def bump (i : Fin (n+1)) : Fin (n+1) :=
  ⟨forward (n+1) i.val,forward_lt (Nat.succ_pos _) _⟩

def back (i : Fin (n+1)) : Fin (n+1) := ⟨i.val-1,by omega⟩

@[simp] theorem bump_cast (i : Fin n) : bump i.castSucc = i.succ := by
  apply Fin.ext
  simp [bump,forward]

@[simp] theorem bump_last : bump (Fin.last n) = 0 := by
  apply Fin.ext
  simp [bump,forward]

@[simp] theorem back_succ (i : Fin n) : back i.succ = i.castSucc := by
  apply Fin.ext
  simp [back]

def along : Base n m → Base n m → Prop
  | .door j, .west k i => k = j ∧ i = 0
  | .door j, .east k i => k = j ∧ i = Fin.last n
  | .west j i, .door k => i = 0 ∧ k = bump j
  | .east j i, .door k => i = Fin.last n ∧ k = bump j
  | .west j i, .core k t | .core j i, .west k t
  | .east j i, .core k t | .core j i, .east k t => k = j ∧ t = i
  | .east j i, .west k t => k = j ∧ i.val+1 = t.val
  | .west j i, .east k t => k = j ∧ t.val+1 = i.val
  | _,_ => False

def enter (L : LiteralTable) : Base n m → Fin n → Prop
  | .east j i,c => i = c.castSucc ∧ j.val < m ∧ L c.val j.val true
  | .west j i,c => i = c.succ ∧ j.val < m ∧ L c.val j.val false
  | _,_ => False

def leave (L : LiteralTable) (c : Fin n) : Base n m → Prop
  | .west j i => i = c.succ ∧ j.val < m ∧ L c.val j.val true
  | .east j i => i = c.castSucc ∧ j.val < m ∧ L c.val j.val false
  | _ => False

def move (L : LiteralTable) : Node n m → Node n m → Prop
  | .inl x,.inl y => along x y
  | .inl x,.inr c => enter L x c
  | .inr c,.inl y => leave L c y
  | .inr _,.inr _ => False

def front (n : ℕ) (j : Fin (m+1)) (b : Bool) : Base n m :=
  if b then west j 0 else east j (Fin.last n)

def walk (w : Valuation) : Base n m → Base n m
  | .door j => front n j (w j)
  | .core j i => if w j then east j i else west j i
  | .west j i => if w j then core j i else
      if i = 0 then door (bump j) else east j (back i)
  | .east j i => if w j then
      (if i = Fin.last n then door (bump j) else west j (bump i)) else core j i

theorem walks (w : Valuation) (a : Base n m) : along a (walk w a) := by
  cases a with
  | door j => cases e : w j <;> simp [walk,front,e,along]
  | core j i => cases e : w j <;> simp [walk,e,along]
  | west j i =>
    cases e : w j
    · cases i using Fin.cases with
      | zero => simp [walk,e,along]
      | succ k => simp [walk,e,along]
    simp [walk,e,along]
  | east j i =>
    cases e : w j
    · simp [walk,e,along]
    cases i using Fin.lastCases with
    | last => simp [walk,e,along]
    | cast k => simp [walk,e,along,Fin.castSucc_ne_last]

end Lanes

end

end Xu.Complexity.Stack
