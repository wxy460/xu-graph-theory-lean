import XuGraph.Chapter07.CayleyColor

namespace Xu
open Finset
open scoped Classical
noncomputable section

namespace Cayley
namespace Frucht
variable {Γ : Type*} [Group Γ] {s : ℕ} {f : Fin s → Γ} {x y z : Γ} {i k : Fin s} {b c : Bool} {j d : ℕ}

def len (i : Fin s) (b : Bool) := 2*i.val + b.toNat

inductive Point (Γ : Type*) (s : ℕ)
  | site (x : Γ)
  | arm (x : Γ) (i : Fin s) (b : Bool) (j : ℕ) (h : j ≤ len i b)

inductive Edge (Γ : Type*) (s : ℕ)
  | bridge (x : Γ) (i : Fin s)
  | spoke (x : Γ) (i : Fin s) (b : Bool)
  | stick (x : Γ) (i : Fin s) (b : Bool) (j : ℕ) (h : j < len i b)

open Point Edge

def tip (f : Fin s → Γ) (x : Γ) (i : Fin s) (b : Bool) :=
  if b then x * f i else x

abbrev center (x : Γ) (i : Fin s) (b : Bool) : Point Γ s := arm x i b 0 (Nat.zero_le _)

def ends (f : Fin s → Γ) : Edge Γ s → Sym2 (Point Γ s)
  | bridge x i => s(center x i false,center x i true)
  | spoke x i b => s(site (tip f x i b),center x i b)
  | stick x i b j h => s(arm x i b j h.le,arm x i b (j+1) h)

def graph (f : Fin s → Γ) : UGraph (Point Γ s) (Edge Γ s) :=
  ⟨⟨site 1⟩,ends f⟩

theorem simple (f : Fin s → Γ) : (graph f).Simple := by
  constructor
  · intro e
    change ¬(ends f e).IsDiag
    cases e <;> simp [ends,center,Sym2.mk_isDiag_iff]
  intro e t h
  change ends f e = ends f t at h
  cases e <;> cases t <;> simp [ends,center] at h <;> grind

def pointEquiv (Γ : Type*) (s : ℕ) :
    Point Γ s ≃ Γ ⊕ Γ × (Σ i : Fin s, Σ b : Bool, Fin (len i b + 1)) where
  toFun
    | site x => .inl x
    | arm x i b j h => .inr (x,⟨i,b,j,Nat.lt_succ_of_le h⟩)
  invFun
    | .inl x => site x
    | .inr (x,⟨i,b,j,h⟩) => arm x i b j (Nat.le_of_lt_succ h)
  left_inv := by rintro (_|⟨x,i,b,j,h⟩) <;> rfl
  right_inv := by rintro (_|⟨x,i,b,j,h⟩) <;> rfl

def edgeEquiv (Γ : Type*) (s : ℕ) :
    Edge Γ s ≃ Γ × (Fin s ⊕ (Σ i : Fin s, Σ b : Bool, Fin (len i b + 1))) where
  toFun
    | bridge x i => (x,.inl i)
    | spoke x i b => (x,.inr ⟨i,b,0,Nat.zero_lt_succ _⟩)
    | stick x i b j h => (x,.inr ⟨i,b,j+1,Nat.succ_lt_succ h⟩)
  invFun
    | (x,.inl i) => bridge x i
    | (x,.inr ⟨i,b,0,_⟩) => spoke x i b
    | (x,.inr ⟨i,b,j+1,h⟩) => stick x i b j (Nat.lt_of_succ_lt_succ h)
  left_inv := by intro e;cases e <;> rfl
  right_inv := by rintro ⟨x,(_|⟨i,b,(_|j),h⟩)⟩ <;> rfl

instance points (Γ : Type*) (s : ℕ) [Fintype Γ] : Fintype (Point Γ s) :=
  Fintype.ofEquiv _ (pointEquiv Γ s).symm

instance edges (Γ : Type*) (s : ℕ) [Fintype Γ] : Fintype (Edge Γ s) :=
  Fintype.ofEquiv _ (edgeEquiv Γ s).symm

theorem count (s : ℕ) :
    Fintype.card (Σ i : Fin s, Σ b : Bool, Fin (len i b + 1)) = 2*s^2+s := by
  have w (k : ℕ) (i : Fin k) :
      Fintype.card (Σ b : Bool, Fin (len i b + 1)) = 4*i.val+3 := by
    rw [Fintype.card_sigma,Fintype.sum_bool,Fintype.card_fin,Fintype.card_fin]
    simp only [len,Bool.toNat_true,Bool.toNat_false]
    omega
  rw [Fintype.card_sigma]
  simp_rw [w]
  induction s with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    rw [ih]
    ring

theorem counts [Fintype Γ] (f : Fin s → Γ) :
    (graph f).order = Fintype.card Γ * (2*s^2+s+1) ∧
    (graph f).size = 2 * Fintype.card Γ * s * (s+1) := by
  rw [UGraph.order,UGraph.size,Fintype.card_congr (pointEquiv Γ s),
    Fintype.card_congr (edgeEquiv Γ s),Fintype.card_prod,Fintype.card_sum,Fintype.card_sum,
    Fintype.card_prod,Fintype.card_fin,count]
  constructor <;> ring

end Frucht

end Cayley

end
end Xu
