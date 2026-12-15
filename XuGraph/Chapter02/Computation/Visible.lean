import XuGraph.Chapter02.Computation.Execution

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

def Seen (Γ : Context A) (T : A → Valuation → Cells M) :=
  ∀ (k : M.K) {i : A → ℕ}, Num Γ i → Obs Γ (fun x w => T x w k (i x))

structure Visible (Γ : Context A) (c : A → Valuation → Board M) : Prop where
  label : Obs Γ (fun x w => (c x w).label)
  state : Obs Γ (fun x w => (c x w).state)
  cells : Seen Γ (fun x w => (c x w).cells)

theorem Seen.replace (t : Seen Γ T) (k : M.K)
    {f : A → Valuation → ℕ → Option (M.Γ k)}
    (a : ∀ {i : A → ℕ}, Num Γ i → Obs Γ (fun x w => f x w (i x))) :
    Seen Γ (fun x w => update (T x w) k (f x w)) := by
  intro l j hj
  by_cases e : l = k
  · subst l
    simp only [update_self]
    exact a hj
  simp only [update_of_ne e]
  exact t l hj

theorem Obs.board [Finite α] {d : A → Valuation → α → Board M}
    (s : Obs Γ f₀) (v : ∀ a, Visible Γ (fun x w => d x w a)) :
    Visible Γ (fun x w => d x w (f₀ x w)) where
  label := s.bind (H := fun x w a => (d x w a).label) fun a => (v a).label
  state := s.bind (H := fun x w a => (d x w a).state) fun a => (v a).state
  cells := by
    intro k j hj
    exact s.bind (H := fun x w a => (d x w a).cells k (j x)) fun a => (v a).cells k hj

variable [∀ k, Fintype (M.Γ k)]

theorem Seen.perform (q : TM2.Stmt M.Γ M.Λ M.σ) {z : A → Valuation → M.σ}
    (r : Obs Γ z) (t : Seen Γ T) : Visible Γ (fun x w => Stack.perform M q (z x w) (T x w)) := by
  induction q generalizing z T with
  | goto f => exact ⟨r.map (some ∘ f),r,t⟩
  | halt => exact ⟨.const none,r,t⟩
  | load f q ih => exact ih (r.map f) t
  | push k f q ih =>
    simp only [Stack.perform]
    apply ih r
    apply t.replace
    intro i hi
    exact (hi.equal (.const 0)).localTest.choose (r.map (some ∘ f)) (t k (hi.sub (.const 1)))
  | peek k f q ih => exact ih (r.map₂ (t k (.const 0)) f) t
  | pop k f q ih =>
    simp only [Stack.perform]
    apply ih (r.map₂ (t k (.const 0)) f)
    apply t.replace
    intro i hi
    exact t k hi.succ
  | branch f p q hp hq =>
    apply (r.map f).board (d := fun x w b => cond b (Stack.perform M p (z x w) (T x w))
      (Stack.perform M q (z x w) (T x w)))
    intro b
    cases b
    · exact hq r t
    exact hp r t

theorem Visible.advance (v : Visible Γ c) :
    Visible Γ (fun x w => Stack.advance (c x w)) := by
  apply v.label.board (d := fun x w l => match l with
    | none => c x w
    | some l => perform M (M.m l) (c x w).state (c x w).cells)
  intro l
  cases l with
  | none => exact v
  | some l => exact v.cells.perform _ v.state

theorem see_start (M : FinTM2) (b : M.Γ M.k₀ ≃ Bool) {s : A → Valuation → Stream}
    (a : ∀ {i : A → ℕ}, Num Γ i → Obs Γ (fun x w => s x w (i x))) :
    Visible Γ (fun x w => start M b (s x w)) := by
  refine ⟨.const _,.const _,?_⟩
  have t : Seen Γ (M := M) (fun _ _ _ _ => none) := by intros k i _;exact Obs.const _
  apply t.replace
  intro i hi
  exact (a hi).map (Option.map b.symm)

theorem Visible.output (b : M.Γ M.k₁ ≃ Bool) (v : Visible Γ c) (h : Num Γ u) :
    Obs Γ (fun x w => Stack.output M b (c x w) (u x)) :=
  (v.cells M.k₁ h).map (Option.map b)

end

end Xu.Complexity.Stack
