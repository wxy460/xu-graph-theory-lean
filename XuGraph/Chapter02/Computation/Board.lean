import XuGraph.Chapter02.Computation.Describes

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

abbrev Config (M : FinTM2) := TM2.Cfg M.Γ M.Λ M.σ

abbrev Cells (M : FinTM2) := ∀ k, ℕ → Option (M.Γ k)

structure Board (M : FinTM2) where
  label : Option M.Λ
  state : M.σ
  cells : Cells M

def observeCfg (M : FinTM2) (c : Config M) : Board M :=
  ⟨c.l,c.var,fun k i => (c.stk k)[i]?⟩

def perform (M : FinTM2) : TM2.Stmt M.Γ M.Λ M.σ → M.σ → Cells M → Board M
  | .push k f q, v, S =>
    perform M q v (update S k (fun i => if i = 0 then some (f v) else S k (i-1)))
  | .peek k f q, v, S => perform M q (f v (S k 0)) S
  | .pop k f q, v, S => perform M q (f v (S k 0)) (update S k (fun i => S k (i+1)))
  | .load a q, v, S => perform M q (a v) S
  | .branch f p q, v, S => cond (f v) (perform M p v S) (perform M q v S)
  | .goto f, v, S => ⟨some (f v),v,S⟩
  | .halt, v, S => ⟨none,v,S⟩

def advance (c : Board M) : Board M :=
  match c.label with
  | none => c
  | some l => perform M (M.m l) c.state c.cells

def tick (M : FinTM2) (c : Config M) : Config M :=
  (TM2.step M.m c).getD c

theorem perform_observeCfg (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : ∀ k, List (M.Γ k)) :
    perform M q v (fun k i => (S k)[i]?) = observeCfg M (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | halt | goto => rfl
  | push k f q ih =>
    rw [perform,TM2.stepAux,← ih]
    congr 1
    funext l i
    by_cases e : l = k
    · subst l
      cases i <;> simp
    simp [update_of_ne e]
  | peek k f q ih =>
    rw [perform,TM2.stepAux,← ih,← List.head?_eq_getElem?]
  | pop k f q ih =>
    rw [perform,TM2.stepAux,← ih,← List.head?_eq_getElem?]
    congr 1
    funext l i
    by_cases e : l = k
    · subst l
      simp
    simp [update_of_ne e]
  | load f q ih => exact ih _ _
  | branch f p q hp hq =>
    rw [perform,TM2.stepAux]
    cases f v
    · exact hq _ _
    exact hp _ _

theorem advance_observeCfg (M : FinTM2) (c : Config M) :
    advance (observeCfg M c) = observeCfg M (tick M c) := by
  obtain ⟨_|l,v,S⟩ := c
  · rfl
  exact perform_observeCfg _ _ _

def additions (M : FinTM2) : TM2.Stmt M.Γ M.Λ M.σ → ℕ
  | .push _ _ q => additions M q + 1
  | .peek _ _ q | .pop _ _ q | .load _ q => additions M q
  | .branch _ p q => max (additions M p) (additions M q)
  | .goto _ | .halt => 0

def width (M : FinTM2) :=
  letI := M.ΛFin
  Finset.univ.sup (fun l => additions M (M.m l))

theorem aux_length (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : ∀ k, List (M.Γ k))
    (h : ∀ k, (S k).length ≤ n) (l : M.K) :
    ((TM2.stepAux q v S).stk l).length ≤ n + additions M q := by
  induction q generalizing n v S with
  | halt | goto => exact h l
  | push k f q ih =>
    rw [TM2.stepAux,additions,show n + (additions M q + 1) = n + 1 + additions M q by omega]
    apply ih
    intro j
    by_cases e : j = k
    · subst j
      simpa using h k
    simpa [update_of_ne e] using (h j).trans (Nat.le_succ n)
  | peek k f q ih | load f q ih => exact ih _ _ h
  | pop k f q ih =>
    rw [TM2.stepAux,additions]
    apply ih
    intro j
    by_cases e : j = k
    · subst j
      simpa using (Nat.sub_le (S k).length 1).trans (h k)
    simpa [update_of_ne e] using h j
  | branch f p q hp hq =>
    rw [TM2.stepAux,additions]
    cases f v
    · exact (hq _ _ h).trans (Nat.add_le_add_left (le_max_right _ _) _)
    exact (hp _ _ h).trans (Nat.add_le_add_left (le_max_left _ _) _)

theorem tick_length (M : FinTM2) (c : Config M) (h : ∀ k, (c.stk k).length ≤ n) (l : M.K) :
    ((tick M c).stk l).length ≤ n + width M := by
  obtain ⟨_|a,v,S⟩ := c
  · exact (h l).trans (Nat.le_add_right _ _)
  letI := M.ΛFin
  exact (aux_length (M.m a) v S h l).trans (Nat.add_le_add_left
    (Finset.le_sup (f := fun l => additions M (M.m l)) (Finset.mem_univ a)) _)

end

end Xu.Complexity.Stack
