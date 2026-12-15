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
abbrev W (j : Fin (m+1)) (i : Fin (n+1)) : Node n m := .inl (west j i)
abbrev E (j : Fin (m+1)) (i : Fin (n+1)) : Node n m := .inl (east j i)
abbrev Ctr (j : Fin (m+1)) (i : Fin (n+1)) : Node n m := .inl (core j i)

def Points (L : LiteralTable) (σ : Equiv.Perm (Node n m)) :=
  Decision.Runs (move L) σ

theorem enough (n m : ℕ) : 3 ≤ Fintype.card (Node n m) := by
  let z : Node n m := Ctr 0 0
  let x : Node n m := E 0 0
  let y : Node n m := W 0 0
  have h := Finset.card_le_univ ({x,y,z} : Finset _)
  simpa [x,y,z,E,W,Ctr] using h

theorem Points.prev (h : Points L σ) (x : Node n m) : move L (σ.symm x) x := by
  simpa using h.2 (σ.symm x)

theorem Points.distinct (h : Points L σ) (x : Node n m) : σ x ≠ σ.symm x :=
  h.1.distinct (enough _ _) x

theorem core_next (h : move L (Ctr j i) a) : a = E j i ∨ a = W j i := by
  rcases a with (⟨k⟩|⟨k,t⟩|⟨k,t⟩|⟨k,t⟩)|c <;> simp [move,along,enter] at h
  all_goals obtain ⟨rfl,rfl⟩ := h; simp [E,W]

theorem core_prev (h : move L a (Ctr j i)) : a = E j i ∨ a = W j i := by
  rcases a with (⟨k⟩|⟨k,t⟩|⟨k,t⟩|⟨k,t⟩)|c <;> simp [move,along,leave] at h
  all_goals obtain ⟨rfl,rfl⟩ := h; simp [E,W]

def Rightward (σ : Equiv.Perm (Node n m)) (j : Fin (m+1)) (i : Fin (n+1)) :=
  σ (Ctr j i) = E j i ∧ σ.symm (Ctr j i) = W j i

def Leftward (σ : Equiv.Perm (Node n m)) (j : Fin (m+1)) (i : Fin (n+1)) :=
  σ (Ctr j i) = W j i ∧ σ.symm (Ctr j i) = E j i

theorem Points.orient (h : Points L σ) (j : Fin (m+1)) (i : Fin (n+1)) :
    Rightward σ j i ∨ Leftward σ j i := by
  have d := h.distinct (Ctr j i)
  unfold Rightward Leftward
  rcases core_next (h.2 (Ctr j i)) with a|a <;>
    rcases core_prev (h.prev (Ctr j i)) with b|b <;> first
      | exact .inl ⟨a,b⟩
      | exact .inr ⟨a,b⟩
      | exact (d (a.trans b.symm)).elim

theorem at_east (h : move L (E j c.castSucc) a ∨ move L a (E j c.castSucc)) :
    a = Ctr j c.castSucc ∨ a = W j c.succ ∨ a = .inr c := by
  rcases a with (⟨k⟩|⟨k,t⟩|⟨k,t⟩|⟨k,t⟩)|d <;>
    simp [move,along,leave,enter,Fin.castSucc_ne_last] at h
  · have r : k = j ∧ t = c.succ := by
      rcases h with ⟨rfl,p⟩|⟨rfl,p⟩ <;> exact ⟨rfl,Fin.ext p.symm⟩
    exact .inr (.inl (by rw [r.1,r.2]))
  · rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact .inl rfl
  · rcases h with ⟨rfl,_⟩|⟨rfl,_⟩ <;> exact .inr (.inr rfl)

theorem at_west (h : move L (W j c.succ) a ∨ move L a (W j c.succ)) :
    a = Ctr j c.succ ∨ a = E j c.castSucc ∨ a = .inr c := by
  rcases a with (⟨k⟩|⟨k,t⟩|⟨k,t⟩|⟨k,t⟩)|d <;>
    simp [move,along,leave,enter] at h
  · rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact .inl rfl
  · rcases h with ⟨rfl,p⟩|⟨rfl,p⟩ <;>
      exact .inr (.inl (by rw [show t = c.castSucc from Fin.ext p]))
  · rcases h with ⟨rfl,_⟩|⟨rfl,_⟩ <;> exact .inr (.inr rfl)

theorem conflict {α : Type} (p : Equiv.Perm α) {e w x y z : α}
    (d : e ≠ w) (ex : e ≠ y) (wx : w ≠ x)
    (pe : p e ≠ p.symm e) (pw : p w ≠ p.symm w)
    (a : p e = x ∨ p e = w ∨ p e = z) (b : p w = y ∨ p w = e ∨ p w = z)
    (u : p x = e) (v : p y = w) : False := by
  have he : p e = z := (a.resolve_left (fun t => pe (t.trans (p.eq_symm_apply.mpr u)))).resolve_left
    (fun t => ex (p.injective (t.trans v.symm)))
  have hw : p w = z := (b.resolve_left (fun t => pw (t.trans (p.eq_symm_apply.mpr v)))).resolve_left
    (fun t => wx (p.injective (t.trans u.symm)))
  exact d (p.injective (he.trans hw.symm))

theorem Points.same (h : Points L σ) (j : Fin (m+1)) (c : Fin n) :
    Rightward σ j c.castSucc ↔ Rightward σ j c.succ := by
  constructor
  · intro d
    rcases h.orient j c.succ with e|e
    · exact e
    exact (conflict σ (by simp [E,W]) (by simp [E,Ctr]) (by simp [W,Ctr])
      (h.distinct (E j c.castSucc)) (h.distinct (W j c.succ))
      (at_east (.inl (h.2 _))) (at_west (.inl (h.2 _))) d.1 e.1).elim
  intro d
  rcases h.orient j c.castSucc with e|e
  · exact e
  exact (conflict σ.symm (by simp [E,W]) (by simp [E,Ctr]) (by simp [W,Ctr])
    (h.distinct (E j c.castSucc)).symm (h.distinct (W j c.succ)).symm
    (at_east (.inr (h.prev _))) (at_west (.inr (h.prev _))) e.2 d.2).elim

theorem Points.constant (h : Points L σ) (j : Fin (m+1)) (i : Fin (n+1)) :
    Rightward σ j i ↔ Rightward σ j 0 := by
  induction i using Fin.induction with
  | zero => rfl
  | succ k ih => exact (h.same j k).symm.trans ih

end Lanes

end

end Xu.Complexity.Stack
