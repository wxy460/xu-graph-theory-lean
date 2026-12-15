import XuGraph.Chapter02.Computation.Lanes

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

abbrev Raw (n m : ℕ) := Fin n ⊕ (Fin (m+1) ⊕ ((Fin (m+1) × Fin (n+1)) × Fin 3))

def unpack : Raw n m → Node n m
  | .inl c => .inr c
  | .inr (.inl j) => .inl (door j)
  | .inr (.inr ((j,i),r)) =>
    if r = 0 then .inl (west j i) else if r = 1 then .inl (core j i) else .inl (east j i)

def toRaw : Node n m → Raw n m
  | .inr c => .inl c
  | .inl (door j) => .inr (.inl j)
  | .inl (west j i) => .inr (.inr ((j,i),0))
  | .inl (core j i) => .inr (.inr ((j,i),1))
  | .inl (east j i) => .inr (.inr ((j,i),2))

def raw : Node n m ≃ Raw n m where
  toFun := toRaw
  invFun := unpack
  left_inv := by rintro (x|c);cases x <;> rfl;rfl
  right_inv := by
    rintro (c|j|⟨⟨j,i⟩,s⟩)
    · rfl
    · rfl
    fin_cases s <;> rfl

def total (n m : ℕ) := n + ((m+1) + (m+1)*(n+1)*3)

def number (n m : ℕ) : Node n m ≃ Fin (total n m) :=
  raw.trans ((Equiv.sumCongr (Equiv.refl _)
    ((Equiv.sumCongr (Equiv.refl _) ((Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans
      finProdFinEquiv)).trans finSumFinEquiv)).trans finSumFinEquiv)

structure Address where
  tag : ℕ
  line : ℕ
  col : ℕ

def address : Node n m → Address
  | .inr c => ⟨4,0,c.val⟩
  | .inl (door j) => ⟨3,j.val,0⟩
  | .inl (west j i) => ⟨0,j.val,i.val⟩
  | .inl (core j i) => ⟨1,j.val,i.val⟩
  | .inl (east j i) => ⟨2,j.val,i.val⟩

def decode (n m z : ℕ) : Address :=
  if z < n then ⟨4,0,z⟩ else if z-n < m+1 then ⟨3,z-n,0⟩ else
  let v := z-n-(m+1)
  ⟨v%3,v/3/(n+1),v/3%(n+1)⟩

theorem decode_triple (i : Fin (n+1)) (j : Fin (m+1)) (r : Fin 3) :
    decode n m (n + (m+1 + (r.val + 3*(i.val+(n+1)*j.val)))) = ⟨r.val,j.val,i.val⟩ := by
  rw [decode,if_neg (by omega),Nat.add_sub_cancel_left,if_neg (by omega),
    Nat.add_sub_cancel_left]
  simp only [Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by omega : 0 < 3),
    Nat.mod_eq_of_lt r.isLt,Nat.div_eq_of_lt r.isLt,Nat.zero_add,
    Nat.add_mul_div_left _ _ (Nat.succ_pos n),Nat.div_eq_of_lt i.isLt,Nat.mod_eq_of_lt i.isLt]

theorem decoded (x : Node n m) : decode n m (number n m x).val = address x := by
  rcases x with (⟨j⟩|⟨j,i⟩|⟨j,i⟩|⟨j,i⟩)|c
  · change decode n m (n + j.val) = ⟨3,j.val,0⟩
    rw [decode,if_neg (by omega),Nat.add_sub_cancel_left,if_pos j.isLt]
  · exact decode_triple i j 0
  · exact decode_triple i j 1
  · exact decode_triple i j 2
  change decode n m c.val = ⟨4,0,c.val⟩
  rw [decode,if_pos c.isLt]

end Lanes

end

end Xu.Complexity.Stack
