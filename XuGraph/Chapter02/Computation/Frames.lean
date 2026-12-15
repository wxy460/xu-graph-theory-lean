import XuGraph.Chapter02.Computation.Visible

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
open Turing
variable {M : FinTM2}
attribute [local instance] FinTM2.ΛFin FinTM2.kFin FinTM2.σFin
variable {T : A → Valuation → Cells M} {c : A → Valuation → Board M}


abbrev Row (M : FinTM2) := (Option M.Λ × M.σ) × (∀ k, Option (M.Γ k))

def row (c : Board M) (i : ℕ) : Row M :=
  ((c.label,c.state),fun k => c.cells k i)

theorem row_ext {c d : Board M} (e : ∀ i, row c i = row d i) : c = d := by
  obtain ⟨a,b,r⟩ := c
  obtain ⟨x,y,s⟩ := d
  simp only [row,Prod.mk.injEq] at e
  rw [(e 0).1.1,(e 0).1.2,show r = s from funext fun k => funext fun i => congrFun (e i).2 k]

def fits (n : ℕ) (c : Board M) := ∀ i, n ≤ i → ∀ k, c.cells k i = none

def sameRows (n : ℕ) (c d : Board M) := ∀ i < n+1, row c i = row d i

theorem sameRows.iff {c d : Board M} (a : fits n c) (b : fits n d) :
    sameRows n c d ↔ c = d := by
  refine ⟨fun h => row_ext fun i => ?_,by rintro rfl _ _;rfl⟩
  by_cases e : i < n+1
  · exact h i e
  have l := congrArg Prod.fst (h 0 (by omega))
  exact Prod.ext l (funext fun k =>
    (a i (by omega) k).trans (b i (by omega) k).symm)

theorem Obs.dependent {α : Type} [Finite α] {β : α → Type} {s : A → Valuation → ∀ i, β i}
    (h : ∀ a, Obs Γ (fun x w => s x w a)) : Obs Γ s := by
  intro f
  exact (Local.all (Q := fun x w a => s x w a = f a) (fun a => h a (f a))).eq
    (by intro x w;exact funext_iff.symm)

variable [∀ k, Fintype (M.Γ k)]

theorem Visible.row (v : Visible Γ c) (hi : Num Γ u) :
    Obs Γ (fun x w => Stack.row (c x w) (u x)) := by
  have a : Obs Γ (fun x w k => (c x w).cells k (u x)) := Obs.dependent fun k => v.cells k hi
  exact (v.label.map₂ v.state Prod.mk).map₂ a Prod.mk

def frame (M : FinTM2) [∀ k, Fintype (M.Γ k)] (w : Valuation) (n t : ℕ) : Board M :=
  let ctl := (readRecord (Row M) w (Nat.pair t 0)).1
  ⟨ctl.1,ctl.2,fun k i => if i < n then (readRecord (Row M) w (Nat.pair t i)).2 k else none⟩

theorem frame_fits (w : Valuation) (n t : ℕ) : fits n (frame M w n t) := by
  intro i h k
  simp [frame,not_lt.mpr h]

theorem visible_frame (hn : Num Γ u) (ht : Num Γ v) :
    Visible Γ (fun x w => frame M w (u x) (v x)) := by
  have o := (ht.pair (.const 0)).record (Row M)
  refine ⟨o.map (fun z => z.1.1),o.map (fun z => z.1.2),?_⟩
  intro k i hi
  exact (hi.lt hn).localTest.choose (((ht.pair hi).record (Row M)).map (fun z => z.2 k))
    (.const none)

def storeRows (a : ℕ → Board M) : Valuation :=
  writeRecords fun i => row (a (Nat.unpair i).1) (Nat.unpair i).2

theorem frame_store (w : Valuation) (a : ℕ → Board M) (t : ℕ) (h : fits n (a t)) :
    frame M (joinBits w (storeRows a)) n t = a t := by
  apply row_ext
  intro i
  simp only [frame,storeRows,read_written,Nat.unpair_pair,row]
  congr 1
  funext k
  split
  · rfl
  exact (h i (by omega) k).symm

theorem clauses_same {d : A → Valuation → Board M} (l : Num Γ u)
    (a : ∀ {B : Type} {Δ : Context B} {r : B → A} (_ : Lift Γ Δ r),
      Visible Δ (fun y w => c (r y) w))
    (b : ∀ {B : Type} {Δ : Context B} {r : B → A} (_ : Lift Γ Δ r),
      Visible Δ (fun y w => d (r y) w)) :
    Clauses Γ (fun x w => sameRows (u x) (c x w) (d x w)) := by
  apply l.succ.allClauses (R := fun x i w => row (c x w) i = row (d x w) i)
  intro B Δ r e i hi _
  exact (((a e).row hi).equal ((b e).row hi)).pos

end

end Xu.Complexity.Stack
